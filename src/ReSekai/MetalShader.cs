using System.Globalization;
using System.Text;
using System.Text.RegularExpressions;

namespace ReSekai;

// 把 GLES3 程序（HLSLcc 写出的 GLSL，各变体以 #if defined(关键字) 合并）改写成 Metal 用的 HLSL。
// 不含逐着色器的特例；遇到不认识的写法一律抛错，不猜测含义。
// 编译时按平台宏选定的分支已经固化在 GLSL 里（片元阶段比较深度的方向、屏幕坐标的上下），从文本上认不出，照原样保留。
static class MetalShader
{
    public const string Include = "Assets/ReSekaiMetal.hlsl";
    const string Own = "own", LinearClamp = "sampler_LinearClamp";
    // GLES3 的裁剪空间深度为 -w（近）到 w（远），纹理行自下而上；以下平台两者都不同。
    const string NotOpenGL = "#if defined(UNITY_REVERSED_Z) || defined(SHADER_API_METAL) || defined(SHADER_API_D3D11) || defined(SHADER_API_VULKAN)";

    static readonly Dictionary<string, string> Types = new[] { ("float", ""), ("int", "i"), ("uint", "u"), ("bool", "b") }
        .SelectMany(k => "234".Select(n => (k.Item2 + "vec" + n, k.Item1 + n)).Prepend((k.Item1, k.Item1))).ToDictionary();
    // mediump 就是游戏里的 half，须保持半精度（HLSL 的 min16float，Metal 的 half）；以 m 开头的名字由 ShaderPrecision 标出。
    static readonly Dictionary<string, string> Constructors = new(Types)
        { ["mfloat"] = "min16float", ["mvec2"] = "min16float2", ["mvec3"] = "min16float3", ["mvec4"] = "min16float4" };
    static readonly Dictionary<string, (string Texture, string? State)> SamplerTypes = new()
    {
        ["sampler2D"] = ("Texture2D", "SamplerState"), ["sampler3D"] = ("Texture3D", "SamplerState"),
        ["samplerCube"] = ("TextureCube", "SamplerState"), ["sampler2DArray"] = ("Texture2DArray", "SamplerState"),
        ["sampler2DShadow"] = ("Texture2D", "SamplerComparisonState"), ["samplerCubeShadow"] = ("TextureCube", "SamplerComparisonState"),
        ["sampler2DArrayShadow"] = ("Texture2DArray", "SamplerComparisonState"), ["sampler2DMS"] = ("Texture2DMS<float4>", null)
    };
    static readonly Dictionary<string, string> Images = new() { ["r32f"] = "float", ["rgba32f"] = "float4", ["rgba16f"] = "float4", ["rgba8"] = "float4" };
    static readonly Dictionary<string, string> Builtins = new()
        { ["gl_Position"] = "float4", ["gl_FragCoord"] = "float4", ["gl_FragDepth"] = "float", ["gl_VertexID"] = "int", ["gl_InstanceID"] = "int" };
    static readonly Dictionary<string, string> Renamed = new()
    {
        ["fract"] = "frac", ["inversesqrt"] = "rsqrt", ["roundEven"] = "round", ["dFdx"] = "ddx", ["dFdy"] = "ddy", ["mix"] = "lerp",
        ["floatBitsToUint"] = "asuint", ["floatBitsToInt"] = "asint", ["uintBitsToFloat"] = "asfloat", ["intBitsToFloat"] = "asfloat", ["mod"] = "rs_mod"
    };
    // 在 GLSL 与 HLSL 中同名同义，或已在 ReSekaiMetal.hlsl 中定义；其余名字必须是构造、改名、纹理函数或着色器自己的函数。
    static readonly HashSet<string> Same = """
        abs acos all any asin atan ceil clamp cos cosh cross degrees distance dot exp exp2 floor isinf isnan length log log2
        max min normalize pow radians reflect refract sign sin sinh smoothstep sqrt step tan tanh trunc
        lessThan lessThanEqual greaterThan greaterThanEqual equal notEqual packHalf2x16 unpackHalf2x16 bitfieldInsert bitfieldExtract
        rs_f if for while switch return
        """.Split((char[]?)null, StringSplitOptions.RemoveEmptyEntries).ToHashSet();
    static readonly HashSet<string> TextureFunctions = ["texture", "textureLod", "texelFetch", "textureGather", "textureGrad", "textureProj",
        "textureOffset", "textureLodOffset", "texelFetchOffset", "textureSize"];
    static readonly HashSet<string> VertexInputs = ["POSITION", "NORMAL", "TANGENT", "COLOR", "BLENDWEIGHTS", "BLENDINDICES"];
    // 全屏 Pass 的来源贴图（URP Blitter 的命名）。GLSL 不记采样状态，而 URP 自己的着色器用线性钳制采样器读它；
    // 越界或在纹素之间取样的 Pass（模糊、色差）依赖这一点，改用贴图自身状态（最近点、重复）会在边缘绕回并出现色边。
    const string BlitSource = "_BlitTexture";
    // 通向裁剪空间的 Unity 矩阵。GLSL 按 OpenGL 的裁剪深度编译，Metal 上这些矩阵给出 w 到 0。位置两种情况都正确，
    // 但着色器还用 OpenGL 的公式从裁剪深度推算其他量（雾的距离、角色为景深写出的模糊半径），见 Stage.Wrap。
    static readonly HashSet<string> ClipMatrices = ["unity_MatrixVP", "glstate_matrix_projection", "glstate_matrix_mvp"];
    static readonly Dictionary<string, bool> StaticMacros = new()
        { ["HLSLCC_ENABLE_UNIFORM_BUFFERS"] = true, ["UNITY_SUPPORTS_UNIFORM_LOCATION"] = true, ["GL_EXT_shader_texture_lod"] = false };

    const string Qualifier = ShaderPrecision.Qualifier;
    static readonly Regex HalfDeclaration = new(@"\b(mediump|lowp)\s+(float|vec[234])\b"), AnyQualifier = new(@"\b(highp|mediump|lowp)\s+");
    static readonly Regex Vector = new(@"\b[biu]?vec[234]\b"), HalfVector = new(@"\bmvec([234])\b"), HalfScalar = new(@"\bmfloat\b");
    static readonly Regex Builtin = new(@"\bgl_\w+"), DepthWrite = new(@"\bgl_FragDepth\s*=(?!=)"), Word = new(@"[A-Za-z_]\w*");
    static readonly Regex CallHead = new(@"\b([A-Za-z_]\w*)\s*\("), MatrixHead = new(@"hlslcc_mtx4x4(\w+)\s*\[");
    static readonly Regex PositionWrite = new(@"^\s*gl_Position(?:\.\w*[xy]\w*)?\s*=");
    static readonly Regex Assignment = new(@"^\s*(\w+)(?:\.\w+)?(?:\[[^\]]*\])?\s*=(?!=)\s*(.*);$");
    static readonly Regex Comparison = new(@"\bhlslcc_zcmp(\w+)");
    static readonly Regex StorageBuffer = new(@"layout\(std430[^)]*\)\s+readonly\s+buffer\s+(\w+)\s*\{\s*\n\s*(\w+)\s+(\w+)\[\]\s*;\s*\n\s*\};");
    static readonly Regex Directive = new(@"^#\s*(if|ifdef|ifndef|elif|else|endif)\b\s*(.*)$"), Define = new(@"^#\s*(define|undef)\b");
    static readonly Regex Dropped = new(@"^#\s*(?:(?:version|extension)\b|define\s+(?:HLSLCC_ENABLE_UNIFORM_BUFFERS|UNITY_UNIFORM|UNITY_SUPPORTS_UNIFORM_LOCATION|UNITY_LOCATION|UNITY_BINDING)\b)");
    static readonly Regex DefaultPrecision = new(@"^precision\s+(\w+)\s+(\w+)\s*;"), Storage = new(@"^RS_SSBO (\w+) (\w+)$");
    static readonly Regex UniformBlock = new(@"^(?:UNITY_BINDING\(\d+\)\s+)?uniform\s+(\w+)\s*\{$"), Struct = new(@"^struct\s+(\w+)\s*\{$");
    static readonly Regex SamplerLine = new(@"^(?:UNITY_LOCATION\(\d+\)\s+)?uniform\s+" + Qualifier + @"(sampler\w+)\s+(\w+)\s*;$");
    static readonly Regex ImageLine = new(@"^(?:writeonly\s+)?layout\(binding\s*=\s*(\d+),\s*(\w+)\)\s+(?:(?:highp|mediump|lowp)\s+)?uniform\s+image2D\s+(\w+)\s*;$");
    static readonly Regex UniformLine = new(@"^uniform\s+" + Qualifier + @"(\w+)\s+(\w+)\s*(?:\[\s*(\w+)\s*\])?\s*;$");
    static readonly Regex PortLine = new(@"^(?:layout\(location\s*=\s*\d+\)\s*)?(flat\s+)?(in|out)\s+" + Qualifier + @"(\w+)\s+(\w+)\s*;$");
    static readonly Regex ArrayMember = new(@"^(\w+)\[(\d+)\]\s+(\w+)\s*;$");
    static readonly Regex Declaration = new("^(?:UNITY_UNIFORM\\s+)?" + Qualifier + @"(\w+)\s+(\w+)\s*(?:\[\s*(\w*)\s*\])?\s*;$");
    static readonly Regex FunctionLine = new("^" + Qualifier + @"(\w+)\s+(\w+)\s*\(([^)]*)\)\s*(\{?)(.*)$");
    static readonly Regex Parameter = new(@"^(?:(in|out|inout)\s+)?" + Qualifier + @"(\w+)\s+(\w+)$");
    static readonly Regex VertexInput = new(@"^in_([A-Z]+?)(\d*)$"), FragmentOutput = new(@"^SV_(?:Target|TARGET)(\d)$");
    static readonly Regex Site = new(@"\brs_site(\d+)\b"), Defined = new(@"defined\s*\(\s*(\w+)\s*\)|defined\s+(\w+)");
    static readonly Regex Pragma = new(@"^#pragma\s+multi_compile\s"), StageStart = new("^#ifdef (VERTEX|FRAGMENT)$");
    static readonly Regex If = new(@"^#\s*if"), EndIf = new(@"^#\s*endif"), Macro = new(@"^\s*#\s*define\s+(\w+)", RegexOptions.Multiline);
    static readonly Regex PlaneDistance = new(@"\(-_ProjectionParams\.y\) \+ _ProjectionParams\.z|_ProjectionParams\.z \+ \(-_ProjectionParams\.y\)|_ProjectionParams\.z - _ProjectionParams\.y");
    static readonly Regex DepthFormula = new(@"\b_ProjectionParams\.\w*[yzw]|\b\w*(?:FogFactor|FogParams)\b");

    // Android 外部图像（相机与视频解码器的画面）只存在于 OpenGL ES，这样的程序在其他图形接口上没有对应物。
    public static bool GlesOnly(string program) => program.Contains("GL_OES_EGL_image_external", StringComparison.Ordinal);

    public static string Convert(string program, bool cullOff, PassSamplers? samplers) => new Program(program.Replace("\r\n", "\n"), cullOff, samplers).Text();

    static InvalidDataException Fail(string message) => new(message);
    static string HlslType(string type, string qualifier = "") => !Types.TryGetValue(type, out var name) ? type
        : ShaderPrecision.Half(qualifier) && name.StartsWith("float", StringComparison.Ordinal) ? "min16" + name : name;
    static string[] Guard(string name, string line) => ["#ifdef RS_DECL_" + name, line, "#endif"];

    // 同一变量在各变体中的宽度可以不同，取最宽的。
    static string Widest(HashSet<string> types, string name) => types.Select(t => t.TrimEnd('2', '3', '4')).Distinct().Count() == 1
        ? types.MaxBy(t => char.IsAsciiDigit(t[^1]) ? t[^1] : '1')! : throw Fail($"{name} 有多种类型：{string.Join(' ', types.Order(StringComparer.Ordinal))}");

    // 第 at 行的赋值所依赖的名字；向上走出 #else、#elif 时跳过与之互斥的分支。
    static HashSet<string> Sources(string[] lines, int at)
    {
        HashSet<string> names = [.. Word.Matches(lines[at][(lines[at].IndexOf('=') + 1)..]).Select(w => w.Value)];
        int nested = 0;
        bool skip = false;
        for (int i = at - 1; i >= 0; i--)
        {
            if (Directive.Match(lines[i].Trim()) is { Success: true } directive)
            {
                string word = directive.Groups[1].Value;
                if (word == "endif") nested++;
                else if (nested == 0) skip = word[0] != 'i';
                else if (word[0] == 'i') nested--;
            }
            else if (!skip && Assignment.Match(lines[i]) is { Success: true } assignment && names.Contains(assignment.Groups[1].Value))
                names.UnionWith(Word.Matches(assignment.Groups[2].Value).Select(w => w.Value));
        }
        return names;
    }

    static int Close(string text, int start, char open = '(', char close = ')')
    {
        int depth = 0;
        for (int i = start; i < text.Length; i++)
        {
            if (text[i] == open) depth++;
            else if (text[i] == close && --depth == 0) return i;
        }
        throw Fail($"{open} 没有闭合：{text}");
    }

    static List<string> Arguments(string text)
    {
        List<string> result = []; int depth = 0, start = 0;
        for (int i = 0; i < text.Length; i++)
        {
            if (text[i] is '(' or '[') depth++;
            else if (text[i] is ')' or ']') depth--;
            else if (text[i] == ',' && depth == 0) { result.Add(text[start..i].Trim()); start = i + 1; }
        }
        if (text[start..].Trim() is { Length: > 0 } last) result.Add(last);
        return result;
    }

    // #if 条件在一组关键字下的值。
    static bool Evaluate(string condition, string[] keywords)
    {
        string text = Defined.Replace(condition, m => keywords.Contains(m.Groups[1].Value + m.Groups[2].Value) ? " 1 " : " 0 ");
        int at = 0;
        bool Take(string token)
        {
            while (at < text.Length && char.IsWhiteSpace(text[at])) at++;
            if (string.CompareOrdinal(text, at, token, 0, token.Length) != 0) return false;
            at += token.Length;
            return true;
        }
        bool Or() { bool value = And(); while (Take("||")) value |= And(); return value; }
        bool And() { bool value = Not(); while (Take("&&")) value &= Not(); return value; }
        bool Not()
        {
            if (Take("!")) return !Not();
            if (Take("0")) return false;
            if (Take("1")) return true;
            if (Take("(")) { bool value = Or(); if (Take(")")) return value; }
            throw Fail("无法判断的条件 #if " + condition);
        }
        bool result = Or();
        return text.AsSpan(at).IsWhiteSpace() ? result : throw Fail("无法判断的条件 #if " + condition);
    }

    // 条件编译的一层；Decided 表示条件只含 StaticMacros，转换时就能判定，不写进输出。
    sealed record Frame(bool Decided, bool Taken, bool Inside, bool Pending) { public bool Live { get; init; } = !Decided || Taken; }

    sealed record Varying(string Name, string Type, string Declared, bool Flat);

    sealed class Stage(char kind, string source, Program program)
    {
        public readonly Dictionary<string, (HashSet<string> Types, bool Flat)> Inputs = [], Outputs = [];
        // 输入或输出是否在所有变体中都声明为 mediump。
        public readonly Dictionary<string, bool> HalfPorts = [];
        readonly ShaderPrecision precision = new(source);
        readonly HashSet<string> builtins = [], states = [];
        readonly Dictionary<string, string> textures = [];
        readonly Dictionary<string, string> images = [], storage = [];
        readonly List<string> body = [], sites = [], siteLines = [];
        bool clip;
        int line;

        bool Vertex => kind == 'V';
        public string Place => (line > 0 ? $"GLSL 程序第 {line} 行，" : "") + (Vertex ? "顶点阶段" : "片元阶段");

        string Expression(string text)
        {
            text = HalfDeclaration.Replace(precision.Line(text), "m$2");
            text = Matrices(Calls(AnyQualifier.Replace(text, "")));
            foreach (var (member, buffer) in storage) text = Regex.Replace(text, $@"\b{member}\s*\[", buffer + "[");
            text = Vector.Replace(text, m => Types[m.Value]);
            text = HalfScalar.Replace(HalfVector.Replace(text, "min16float$1"), "min16float");
            foreach (Match m in Builtin.Matches(text)) builtins.Add(Builtins.ContainsKey(m.Value) ? m.Value : throw Fail("内置变量 " + m.Value));
            return text;
        }

        // 改写构造、改名的内置函数和纹理函数；先处理内层参数，纹理读取的编号才与程序执行顺序一致。
        string Calls(string text)
        {
            StringBuilder result = new(); int at = 0;
            for (Match m; (m = CallHead.Match(text, at)).Success;)
            {
                if (m.Index > at && text[m.Index - 1] == '.') throw Fail("成员函数 " + m.Groups[1].Value);
                int open = m.Index + m.Length - 1, close = Close(text, open);
                var arguments = Arguments(Calls(text[(open + 1)..close]));
                result.Append(text, at, m.Index - at).Append(Call(m.Groups[1].Value, arguments));
                at = close + 1;
            }
            return result.Append(text, at, text.Length - at).ToString();
        }

        string Call(string name, List<string> a)
        {
            string all = string.Join(", ", a);
            if (Constructors.TryGetValue(name, out var type)) return a.Count == 1 ? $"(({type})({all}))" : $"{type}({all})";
            if (Renamed.TryGetValue(name, out var renamed)) return $"{renamed}({all})";
            if (name == "atan" && a.Count == 2) return $"atan2({all})";
            if (TextureFunctions.Contains(name)) return Read(name, a);
            if (name == "imageStore")
            {
                if (a.Count != 3 || !images.TryGetValue(a[0], out var element)) throw Fail("无法识别的 imageStore：" + all);
                return $"{a[0]}[{a[1]}] = ({element}){(element == "float" ? $"({a[2]}).x" : a[2])}";
            }
            return Same.Contains(name) || precision.IsFunction(name) ? $"{name}({all})" : throw Fail("未知函数 " + name);
        }

        string Read(string function, List<string> a)
        {
            if (a.Count == 0 || !textures.TryGetValue(a[0], out var type)) throw Fail($"{function} 读取未知贴图 {a.FirstOrDefault()}");
            switch (function, a.Count)
            {
                case ("texelFetch", 3): return $"rs_fetch({a[0]}, {a[1]}, {a[2]})";
                case ("texture", 2): return $"rs_tex({a[0]}, {Sampler(a[0])}, {a[1]})";
                case ("texture", 3) when !type.EndsWith("Shadow", StringComparison.Ordinal): return $"rs_texb({a[0]}, {Sampler(a[0])}, {a[1]}, {a[2]})";
                case ("textureLod", 3): return $"rs_texl({a[0]}, {Sampler(a[0])}, {a[1]}, {a[2]})";
                case ("textureGather", 2) when type == "sampler2D": return $"rs_gather0({a[0]}, {Sampler(a[0])}, {a[1]})";
                case ("textureGather", 3) when type == "sampler2D" && a[2] is "0" or "1" or "2" or "3": return $"rs_gather{a[2]}({a[0]}, {Sampler(a[0])}, {a[1]})";
                default: throw Fail($"不支持的纹理函数 {function}({string.Join(", ", a)})");
            }
        }

        // 一次读取所用的采样器。有 Vulkan 程序时以它为准；没有时，全屏 Pass 的来源贴图按线性钳制读取。
        string Sampler(string texture)
        {
            string? state = Own;
            if (program.Samplers is null) { if (program.Screen && texture == BlitSource) state = LinearClamp; }
            else if (program.Samplers.TryGetValue((kind, texture), out var read)) { state = read.State; program.Used.Add((kind, texture)); }
            else if (texture == BlitSource) throw Fail($"Vulkan 程序中没有 {texture} 的采样记录");
            // 游戏按关键字或位置以不同方式读取同一贴图，要等整个阶段转换完才能确定。
            if (state is null) { sites.Add(texture); return "rs_site" + (sites.Count - 1); }
            if (state == Own) return "sampler" + texture;
            states.Add(state);
            return state;
        }

        // 确定各 rs_siteN 在每个变体中的状态：记录按程序顺序给出一个变体的全部读取，与该变体 #if 之后留下的编号逐一对应。
        void SettleSites()
        {
            var found = sites.Select(_ => new List<(string[] Keywords, string State)>()).ToArray();
            foreach (string texture in sites.Distinct())
                foreach (var (keywords, reads) in program.Samplers![(kind, texture)].Variants)
                {
                    if (keywords.FirstOrDefault(k => !program.Keywords.Contains(k)) is { } unknown) throw Fail($"采样记录中的 {unknown} 不是此 Pass 的关键字");
                    int[] active = ActiveSites(keywords).Where(i => sites[i] == texture).ToArray();
                    if (active.Length != reads.Length) throw Fail($"{texture} 在关键字 [{string.Join(' ', keywords)}] 下有 {active.Length} 次读取，采样记录为 {reads.Length} 次");
                    for (int i = 0; i < active.Length; i++) found[active[i]].Add((keywords, reads[i]));
                }
            for (int i = 0; i < found.Length; i++)
            {
                string[] values = found[i].Select(v => v.State).Distinct().ToArray();
                if (values.Length == 0) throw Fail($"{sites[i]} 有一次读取不属于任何采样记录中的变体");
                states.UnionWith(values.Where(v => v != Own));
                string Line(string state) => $"#define rs_site{i} {(state == Own ? "sampler" + sites[i] : state)}";
                if (values.Length == 1) { siteLines.Add(Line(values[0])); continue; }
                string[] States(string keyword, bool on) => found[i].Where(v => v.Keywords.Contains(keyword) == on).Select(v => v.State).Distinct().ToArray();
                string split = found[i].SelectMany(v => v.Keywords).Order(StringComparer.Ordinal).FirstOrDefault(k => States(k, true).Length == 1 && States(k, false).Length == 1)
                    ?? throw Fail($"{sites[i]} 有一次读取的采样状态取决于多个关键字");
                siteLines.AddRange([$"#if defined({split})", Line(States(split, true)[0]), "#else", Line(States(split, false)[0]), "#endif"]);
            }
        }

        List<int> ActiveSites(string[] keywords)
        {
            List<int> result = []; Stack<(bool Live, bool Taken)> stack = [];
            foreach (string text in body)
            {
                var m = Directive.Match(text);
                if (!m.Success)
                {
                    if (stack.All(f => f.Live)) result.AddRange(Site.Matches(text).Select(s => int.Parse(s.Groups[1].Value, CultureInfo.InvariantCulture)));
                    continue;
                }
                string directive = m.Groups[1].Value, argument = m.Groups[2].Value;
                bool taken = directive is "elif" or "else" or "endif" && stack.Pop().Taken;
                if (directive == "endif") continue;
                bool value = !taken && directive switch
                {
                    "ifdef" => keywords.Contains(argument), "ifndef" => !keywords.Contains(argument),
                    "else" => true, _ => Evaluate(argument, keywords)
                };
                stack.Push((value, taken || value));
            }
            return result;
        }

        // hlslcc_mtx4x4NAME[k] 是矩阵 NAME 的第 k 列；Unity 以 NAME 绑定矩阵本身。
        string Matrices(string text)
        {
            StringBuilder result = new(); int at = 0;
            for (Match m; (m = MatrixHead.Match(text, at)).Success;)
            {
                int open = m.Index + m.Length - 1, close = Close(text, open, '[', ']'), start = m.Index;
                string name = m.Groups[1].Value, column = text[(open + 1)..close].Trim();
                if (start > at && text[start - 1] == '.')
                {
                    // 结构体成员（实例化数组）：transpose 须包住点号之前的整个表达式。
                    int depth = 0;
                    for (start--; start > at; start--)
                    {
                        char c = text[start - 1];
                        if (c == ']') depth++;
                        else if (c == '[') depth--;
                        else if (depth == 0 && !char.IsLetterOrDigit(c) && c is not ('_' or '.')) break;
                    }
                    result.Append(text, at, start - at).Append($"transpose({text[start..m.Index]}{name})[{column}]");
                }
                else
                {
                    int size = program.MatrixSizes.GetValueOrDefault(name, 4);
                    bool depth = size == 4 && Vertex && ClipMatrices.Contains(name) && program.OpenGLDepth;
                    clip |= depth;
                    result.Append(text, at, start - at).Append(depth ? $"rs_clip(transpose({name})[{column}])"
                        : size == 4 ? $"transpose({name})[{column}]" : $"transpose({name}[({column}) / 4])[({column}) % 4]");
                }
                at = close + 1;
            }
            return result.Append(text, at, text.Length - at).ToString();
        }

        string Declare(string type, string name, Group size, string qualifier)
        {
            const string matrix = "hlslcc_mtx4x4";
            if (name.StartsWith("hlslcc_mtx", StringComparison.Ordinal) && !name.StartsWith(matrix, StringComparison.Ordinal)) throw Fail("不是 4x4 的矩阵 " + name);
            if (!name.StartsWith(matrix, StringComparison.Ordinal)) return $"{HlslType(type, qualifier)} {name}{(size.Success ? $"[{size.Value}]" : "")}";
            if (type != "vec4" || !int.TryParse(size.Value, NumberStyles.None, CultureInfo.InvariantCulture, out int columns) || columns % 4 != 0)
                throw Fail($"矩阵数组 {type} {name}[{size.Value}]");
            name = name[matrix.Length..];
            program.MatrixSizes[name] = columns;
            return $"{(ShaderPrecision.Half(qualifier) ? "min16" : "")}float4x4 {name}{(columns == 4 ? "" : $"[{columns / 4}]")}";
        }

        public void Translate()
        {
            string text = source;
            // sampler2DShadow hlslcc_zcmpNAME 是 HLSLcc 为比较读取另写的一份声明，Unity 只认 NAME。
            foreach (string name in Comparison.Matches(text).Select(m => m.Groups[1].Value).Distinct().Order(StringComparer.Ordinal).ToArray())
            {
                if (Regex.IsMatch(text, $@"\b(?:texture\w*|texelFetch)\(\s*{name}\b")) throw Fail(name + " 同时有带比较和不带比较的读取");
                text = Regex.Replace(text, $@"^[^\n]*\buniform\b[^\n]*\bsampler\w+\s+{name}\s*;$", "", RegexOptions.Multiline);
                text = Regex.Replace(text, $@"\bhlslcc_zcmp{name}\b", name);
            }
            // 存储缓冲（程序化实例化）折成一行，补回换行以保持行号。
            text = StorageBuffer.Replace(text, m =>
            {
                storage[m.Groups[3].Value] = m.Groups[1].Value;
                return $"RS_SSBO {m.Groups[2].Value} {m.Groups[1].Value}" + new string('\n', m.Value.Count(c => c == '\n'));
            });
            Stack<Frame> stack = [];
            bool inside = false, pending = false;
            foreach (string raw in text.Split('\n'))
            {
                line++;
                string full = raw.TrimEnd(), code = full.Trim();
                if (code.StartsWith('#')) { Preprocess(code, stack, ref inside, ref pending); continue; }
                if (code.Length == 0 || !stack.All(f => f.Live)) continue;
                if (inside)
                {
                    // HLSLcc 把函数的右花括号写在行首。
                    inside = full != "}";
                    if (Vertex && program.Screen && program.MatrixWrites.Contains(line)) body.Add("#define RS_MATRIX 1");
                    body.Add(inside ? Expression(full) : "}");
                }
                else if (pending)
                {
                    if (code != "{") throw Fail("函数头之后应为 {：" + code);
                    body.Add("{"); inside = true; pending = false;
                }
                else if (!Uniform(code) && !Port(code) && !Member(full, code) && !Function(code, ref inside, ref pending)) throw Fail("无法识别的行：" + code);
            }
            line = 0;
            if (stack.Count > 0) throw Fail("#if 没有闭合");
            if (inside || pending) throw Fail("函数没有闭合");
            SettleSites();
        }

        void Preprocess(string code, Stack<Frame> stack, ref bool inside, ref bool pending)
        {
            var m = Directive.Match(code);
            if (!m.Success)
            {
                if (!stack.All(f => f.Live) || Dropped.IsMatch(code)) return;
                if (!Define.IsMatch(code)) throw Fail("预处理行 " + code);
                body.Add(code);
                return;
            }
            string directive = m.Groups[1].Value, argument = m.Groups[2].Value.Trim();
            foreach (Match word in Word.Matches(argument))
                if (!program.Macros.Contains(word.Value) && !StaticMacros.ContainsKey(word.Value) && word.Value != "defined") throw Fail($"{code}：{word.Value} 不是此 Pass 的关键字");
            if (directive is "if" or "ifdef" or "ifndef")
            {
                bool decided = StaticMacros.TryGetValue(argument, out bool value);
                if (!decided && stack.All(f => f.Live)) body.Add(code);
                stack.Push(new(decided, value != (directive == "ifndef"), inside, pending));
                return;
            }
            if (!stack.TryPop(out var top)) throw Fail("多余的 " + code);
            if (top.Decided && directive == "elif") throw Fail("固定宏之后不能有 #elif");
            if (!top.Decided && stack.All(f => f.Live)) body.Add(code);
            if (directive == "endif") return;
            if (!top.Decided) (inside, pending) = (top.Inside, top.Pending);     // 各分支都从 #if 处的状态开始
            stack.Push(top.Decided ? top with { Live = !top.Taken } : top);
        }

        bool Uniform(string code)
        {
            Match m;
            if ((m = DefaultPrecision.Match(code)).Success)
            {
                if (m.Groups[2].Value == "float" && m.Groups[1].Value != "highp") throw Fail("默认精度 " + code);
            }
            else if ((m = Storage.Match(code)).Success) body.Add($"StructuredBuffer<{m.Groups[1].Value}> {m.Groups[2].Value};");
            else if (code is "};" or "}") body.Add("};");
            else if ((m = UniformBlock.Match(code)).Success) body.Add($"cbuffer {m.Groups[1].Value} {{");
            else if ((m = Struct.Match(code)).Success) body.Add($"struct {m.Groups[1].Value} {{");
            else if ((m = SamplerLine.Match(code)).Success)
            {
                string type = m.Groups[2].Value, name = m.Groups[3].Value;
                if (!SamplerTypes.TryGetValue(type, out var sampler)) throw Fail("采样器类型 " + type);
                textures[name] = type;
                // 只有贴图本身声明为 min16float4，读出的值才从一开始就是半精度；读完再转换，编译器仍会保留单精度的值参与后面的比较。
                bool half = ShaderPrecision.Half(m.Groups[1].Value) && sampler.State == "SamplerState";
                body.Add($"{sampler.Texture}{(half ? "<min16float4>" : "")} {name};{(sampler.State is null ? "" : $" {sampler.State} sampler{name};")}");
            }
            else if ((m = ImageLine.Match(code)).Success)
            {
                if (!Images.TryGetValue(m.Groups[2].Value, out var element)) throw Fail("图像格式 " + m.Groups[2].Value);
                images[m.Groups[3].Value] = element;
                body.Add($"RWTexture2D<{element}> {m.Groups[3].Value} : register(u{m.Groups[1].Value});");
            }
            else if ((m = UniformLine.Match(code)).Success) body.Add(Declare(m.Groups[2].Value, m.Groups[3].Value, m.Groups[4], m.Groups[1].Value) + ";");
            else return false;
            return true;
        }

        bool Port(string code)
        {
            var m = PortLine.Match(code);
            if (!m.Success) return false;
            string qualifier = m.Groups[3].Value, type = m.Groups[4].Value, name = m.Groups[5].Value;
            if (!Types.ContainsKey(type)) throw Fail("输入输出类型 " + type);
            var ports = m.Groups[2].Value == "in" ? Inputs : Outputs;
            if (!ports.TryGetValue(name, out var port)) ports[name] = port = ([], m.Groups[1].Success);
            port.Types.Add(HlslType(type));
            HalfPorts[name] = HalfPorts.GetValueOrDefault(name, true) && ShaderPrecision.Half(qualifier);
            // 变体之间输入输出不同，入口函数按 RS_DECL_ 判断当前变体有没有声明。
            body.AddRange([$"static {HlslType(type, qualifier)} {name};", $"#define RS_DECL_{name} 1"]);
            return true;
        }

        bool Member(string full, string code)
        {
            bool indented = full[0] is '\t' or ' ';
            var m = ArrayMember.Match(code);
            if (m.Success && full[0] == '\t') { body.Add($"\t{HlslType(m.Groups[1].Value)} {m.Groups[3].Value}[{m.Groups[2].Value}];"); return true; }
            m = Declaration.Match(code);
            if (!m.Success || !indented && (!Types.ContainsKey(m.Groups[2].Value) || code.StartsWith("UNITY_UNIFORM", StringComparison.Ordinal))) return false;
            body.Add((indented ? "\t" : "static ") + Declare(m.Groups[2].Value, m.Groups[3].Value, m.Groups[4], m.Groups[1].Value) + ";");
            return true;
        }

        bool Function(string code, ref bool inside, ref bool pending)
        {
            var m = FunctionLine.Match(code);
            string type = m.Groups[2].Value, name = m.Groups[3].Value, parameters = m.Groups[4].Value, rest = m.Groups[6].Value;
            if (!m.Success || type != "void" && !Types.ContainsKey(type)) return false;
            string head = "void rs_main()";
            if (name != "main") head = $"{HlslType(type, m.Groups[1].Value)} {name}({string.Join(", ", Arguments(parameters).Select(p =>
            {
                var part = Parameter.Match(p);
                if (!part.Success) throw Fail("函数参数 " + p);
                return (part.Groups[1].Value is "out" or "inout" ? part.Groups[1].Value + " " : "") + HlslType(part.Groups[3].Value, part.Groups[2].Value) + " " + part.Groups[4].Value;
            }))})";
            else if (parameters.Trim() is not ("" or "void")) throw Fail("main 带有参数");
            if (m.Groups[5].Length == 0) { body.Add(head); pending = true; }
            else if (rest.Length == 0) { body.Add(head + " {"); inside = true; }
            else body.Add(rest.EndsWith('}') ? $"{head} {{ {Expression(rest[..^1])} }}" : throw Fail("函数行 " + code));
            return true;
        }

        string PortType(string name, HashSet<string> types)
        {
            string type = Widest(types, name);
            return type.StartsWith("float", StringComparison.Ordinal) && HalfPorts[name] ? "min16" + type : type;
        }

        // 本阶段的全部 HLSL：全局声明、转换后的程序和入口函数。
        public List<string> Text()
        {
            List<string> result = [.. states.Order(StringComparer.Ordinal).Select(s => $"SamplerState {s};"), .. siteLines];
            if (clip) result.AddRange(["static bool rs_gldepth;", NotOpenGL, "float4 rs_clip(float4 c) { return rs_gldepth ? float4(c.xy, c.w - 2.0 * c.z, c.w) : c; }",
                "#else", "float4 rs_clip(float4 c) { return c; }", "#endif"]);
            result.AddRange(builtins.Order(StringComparer.Ordinal).Select(b => $"static {Builtins[b]} {b};"));
            foreach (string text in body)
            {
                // 从不写 gl_FragDepth 的变体不能有深度输出：片元阶段写深度而目标没有深度附件时，Metal 建不出这个 Pass，什么也不画
                // （URP 的 CopyDepth 按关键字写颜色或深度，曾因此使 _CameraDepthTexture 为空，所有读场景深度的效果都得到远平面）。
                // 宏定义在每次赋值之前、与赋值处于同一 #if 内，下面的入口就会随变体变化。
                if (!Vertex && DepthWrite.IsMatch(text)) result.AddRange(["#ifndef RS_DECL_gl_FragDepth", "#define RS_DECL_gl_FragDepth 1", "#endif"]);
                result.Add(text);
            }
            result.AddRange(Vertex ? VertexEntry() : FragmentEntry());
            return result;
        }

        IEnumerable<string> Interpolators(string position) => ["struct rs_V2F {", $"\tfloat4 {position} : SV_POSITION;",
            .. program.Varyings.Select((v, i) => $"\t{(v.Flat ? "nointerpolation " : "")}{v.Declared} {v.Name} : TEXCOORD{i};"), "};"];

        List<string> VertexEntry()
        {
            List<string> result = ["struct rs_VIn {"];
            string[] inputs = Inputs.Keys.Order(StringComparer.Ordinal).ToArray();
            foreach (string name in inputs)
            {
                var m = VertexInput.Match(name);
                string semantic = m.Groups[1].Value, index = m.Groups[2].Value;
                if (semantic == "TEXCOORD") semantic += index;
                else if (!VertexInputs.Contains(semantic) || index is not ("" or "0")) throw Fail("顶点输入 " + name);
                result.Add($"\t{PortType(name, Inputs[name].Types)} {name} : {semantic};");
            }
            if (builtins.Contains("gl_VertexID")) result.Add("\tuint rs_vid : SV_VertexID;");
            if (builtins.Contains("gl_InstanceID")) result.Add("\tuint rs_iid : SV_InstanceID;");
            result.AddRange(["};", .. Interpolators("gl_Position"), "rs_V2F rs_vert(rs_VIn i) {"]);
            foreach (string name in inputs) result.AddRange(Guard(name, $"\t{name} = i.{name};"));
            if (builtins.Contains("gl_VertexID")) result.Add("\tgl_VertexID = (int)i.rs_vid;");
            if (builtins.Contains("gl_InstanceID")) result.Add("\tgl_InstanceID = (int)i.rs_iid;");
            // 主体运行两次：位置用平台自己的裁剪深度，交给片元阶段的量用 GLSL 公式所依据的 OpenGL 深度。
            // 与裁剪深度无关的部分两次结果相同，编译器会合并。
            result.Add(clip ? "\trs_gldepth = false; rs_main();" : "\trs_main();");
            result.AddRange(["\trs_V2F o = (rs_V2F)0;", "\to.gl_Position = gl_Position;"]);
            if (clip) result.Add("\trs_gldepth = true; rs_main();");
            if (program.Screen)
            {
                // 直接按 OpenGL 写出的裁剪空间：深度换成 Unity 的反向深度；纹理行自上而下的平台还要把画面翻过来，
                // 按 OpenGL 写的纹理坐标才对得上行。翻转会颠倒绕序，因此只在 Cull Off 时进行。
                if (program.MatrixWrites.Count > 0) result.Add("#ifndef RS_MATRIX");
                result.AddRange([NotOpenGL, "\to.gl_Position.z = (o.gl_Position.w - o.gl_Position.z) * 0.5;"]);
                // 位置由脚本给出时不能翻转画面，要翻转的是四边形的纹理坐标：编号 0 与 1、2 与 3 只差上下，用另一个编号再算一次即可。
                if (program.Placed) { if (builtins.Contains("gl_VertexID")) result.Add("\tgl_VertexID ^= 1; rs_main();"); }
                else if (program.CullOff) result.Add("\to.gl_Position.y = -o.gl_Position.y;");
                result.Add("#endif");
                if (program.MatrixWrites.Count > 0) result.Add("#endif");
            }
            foreach (var varying in program.Varyings)
            {
                string name = varying.Name; var types = Outputs[name].Types;
                result.AddRange(Guard(name, types.Count > 1 || !types.Contains(varying.Type) ? $"\to.{name} = rs_pad({name});" : $"\to.{name} = {name};"));
            }
            result.AddRange(["\treturn o;", "}"]);
            return result;
        }

        List<string> FragmentEntry()
        {
            List<string> result = [.. Interpolators("rs_pos"), "struct rs_FOut {"];
            string[] targets = Outputs.Keys.Order(StringComparer.Ordinal).ToArray();
            foreach (string name in targets)
            {
                var m = FragmentOutput.Match(name);
                if (!m.Success) throw Fail("片元输出 " + name);
                result.AddRange(Guard(name, $"\t{PortType(name, Outputs[name].Types)} {name} : SV_Target{m.Groups[1].Value};"));
            }
            bool depth = builtins.Contains("gl_FragDepth");
            if (depth) result.AddRange(Guard("gl_FragDepth", "\tfloat rs_depth : SV_Depth;"));
            result.AddRange(["};", "rs_FOut rs_frag(rs_V2F i) {"]);
            foreach (var varying in program.Varyings.Where(v => Inputs.ContainsKey(v.Name))) result.AddRange(Guard(varying.Name, $"\t{varying.Name} = i.{varying.Name};"));
            // OpenGL 的 gl_FragCoord.w 是 1/w。
            if (builtins.Contains("gl_FragCoord")) result.Add("\tgl_FragCoord = float4(i.rs_pos.xyz, 1.0 / i.rs_pos.w);");
            result.AddRange(["\trs_main();", "\trs_FOut o = (rs_FOut)0;"]);
            foreach (string name in targets) result.AddRange(Guard(name, Outputs[name].Types.Count > 1 ? $"\to.{name} = rs_pad({name});" : $"\to.{name} = {name};"));
            if (depth) result.AddRange(Guard("gl_FragDepth", "\to.rs_depth = gl_FragDepth;"));
            result.AddRange(["\treturn o;", "}"]);
            return result;
        }
    }

    sealed class Program
    {
        public readonly Dictionary<string, int> MatrixSizes = [];
        // State 为 null 表示各变体或各次读取的状态不同，要逐变体查 Variants。
        public readonly Dictionary<(char Stage, string Texture), (string? State, List<(string[] Keywords, string[] States)> Variants)>? Samplers;
        public readonly HashSet<(char Stage, string Texture)> Used = [];
        public readonly HashSet<string> Keywords, Macros;
        // Placed：全屏 Pass 的位置由脚本给出（图集中的一块、镜头光晕等），脚本已按平台换算过。
        public readonly bool CullOff, OpenGLDepth, Screen, Placed;
        // 用矩阵算出位置的行；同一 Pass 可以按关键字在两种写法之间切换。
        public readonly HashSet<int> MatrixWrites = [];
        public readonly List<Varying> Varyings = [];
        readonly string[] pragmas;
        readonly Stage vertex, fragment;

        public Program(string source, bool cullOff, PassSamplers? samplers)
        {
            CullOff = cullOff;
            Samplers = samplers?.Reads.ToDictionary(r => r.Key, r => (r.Value.SelectMany(v => v.States).Distinct().ToArray() is [var only] ? only : null, r.Value));
            string[] lines = source.Split('\n');
            pragmas = lines.Where(l => l.StartsWith("#pragma", StringComparison.Ordinal)).ToArray();
            if (pragmas.FirstOrDefault(p => !Pragma.IsMatch(p)) is { } unknown) throw Fail("无法识别的 " + unknown);
            Keywords = pragmas.SelectMany(p => p.Split((char[]?)null, StringSplitOptions.RemoveEmptyEntries).Skip(2)).Where(w => w.Trim('_').Length > 0).ToHashSet();
            // #if 只能判断此 Pass 的关键字和程序自己定义的宏。
            Macros = [.. Keywords, .. Macro.Matches(source).Select(m => m.Groups[1].Value)];
            Dictionary<string, string> stages = [];
            for (int i = 0; i < lines.Length; i++)
            {
                var m = StageStart.Match(lines[i]);
                if (m.Success)
                {
                    int start = i + 1, depth = 1;
                    for (i = start; i < lines.Length; i++)
                        if (If.IsMatch(lines[i])) depth++;
                        else if (EndIf.IsMatch(lines[i]) && --depth == 0) break;
                    // 前面补空行，使阶段内的行号等于程序内的行号。
                    stages[m.Groups[1].Value] = new string('\n', start) + string.Join('\n', lines[start..i]);
                }
                else if (lines[i].Trim().Length > 0 && !lines[i].StartsWith("#pragma", StringComparison.Ordinal)) throw Fail("阶段之外的行：" + lines[i]);
            }
            if (!stages.TryGetValue("VERTEX", out var vertexText) || !stages.TryGetValue("FRAGMENT", out var fragmentText)) throw Fail("缺少顶点或片元阶段");
            // 顶点阶段里，只有把裁剪深度换算成距离的公式才含有 OpenGL 的深度范围，它们要用到近、远平面或雾系数；其余程序原样传递裁剪深度
            // （例如交给脚本按当前平台生成的矩阵）。单独的“远减近”是长度，与平台无关。
            OpenGLDepth = DepthFormula.IsMatch(PlaneDistance.Replace(source, ""));
            // 位置不经过矩阵的是全屏 Pass，直接按 OpenGL 的约定写出裁剪空间。
            string[] text = vertexText.Split('\n');
            for (int i = 0; i < text.Length; i++)
            {
                if (!PositionWrite.IsMatch(text[i])) continue;
                var sources = Sources(text, i);
                if (sources.Any(s => s.StartsWith("hlslcc_mtx", StringComparison.Ordinal))) { MatrixWrites.Add(i + 1); continue; }
                Screen = true;
                Placed |= sources.Any(s => s[0] == '_' || s.StartsWith("unity_", StringComparison.Ordinal));
            }
            if (Placed && (MatrixWrites.Count > 0 || vertexText.Contains("gl_VertexID", StringComparison.Ordinal) && !vertexText.Contains("uint(gl_VertexID) >> ", StringComparison.Ordinal)))
                throw Fail("位置由脚本给出，但不是按顶点编号生成的四边形");
            vertex = new('V', vertexText, this); fragment = new('F', fragmentText, this);
            foreach (var stage in new[] { vertex, fragment })
                try { stage.Translate(); }
                catch (InvalidDataException error) { throw new InvalidDataException($"{stage.Place}：{error.Message}", error); }
            foreach (var (name, port) in vertex.Outputs.Where(p => p.Key != "gl_Position").OrderBy(p => p.Key, StringComparer.Ordinal))
            {
                string type = Widest(fragment.Inputs.TryGetValue(name, out var input) ? [.. port.Types, .. input.Types] : port.Types, name);
                // 两个阶段的所有变体都是半精度时才按半精度传递。
                bool half = type.StartsWith("float", StringComparison.Ordinal) && vertex.HalfPorts[name] && fragment.HalfPorts.GetValueOrDefault(name, true);
                Varyings.Add(new(name, type, half ? "min16" + type : type, port.Flat));
            }
            if (fragment.Inputs.Keys.FirstOrDefault(n => Varyings.All(v => v.Name != n)) is { } missing) throw Fail($"片元输入 {missing} 没有由顶点阶段写出");
            // 采样记录与程序对不上时画面会无声地出错，因此必须中止。
            if (Samplers?.Where(s => s.Value.State != Own && !Used.Contains(s.Key)).Select(s => s.Key.Texture).FirstOrDefault() is { } stale) throw Fail($"采样记录中的 {stale} 在程序里没有读取");
        }

        public string Text() => string.Join('\n', (string[])["#pragma only_renderers metal", "#pragma vertex rs_vert", "#pragma fragment rs_frag", "#pragma target 4.5",
            .. pragmas, $"#include \"{Include}\"", "#if defined(SHADER_STAGE_VERTEX)", .. vertex.Text(), "#endif", "#if defined(SHADER_STAGE_FRAGMENT)", .. fragment.Text(), "#endif"]);
    }
}
