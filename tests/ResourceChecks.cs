using System.Text;
using ReSekai;

static class ResourceChecks
{
    // 不依赖安卓包：用一个 HLSLcc 写法的小程序走完从 Shader 对象到 .shader 的全过程。
    public static void Basic()
    {
        static void Require(bool condition, string reason) { if (!condition) throw new Exception("Metal 着色器检查失败：" + reason); }
        const string vertex = """
            uniform 	vec4 unity_FogParams;
            uniform 	vec4 hlslcc_mtx4x4unity_MatrixVP[4];
            in highp vec4 in_POSITION0;
            in mediump vec2 in_TEXCOORD0;
            out mediump vec2 vs_TEXCOORD0;
            out highp float vs_TEXCOORD1;
            vec4 u_xlat0;
            void main()
            {
                u_xlat0 = in_POSITION0.yyyy * hlslcc_mtx4x4unity_MatrixVP[1];
                u_xlat0 = hlslcc_mtx4x4unity_MatrixVP[0] * in_POSITION0.xxxx + u_xlat0;
                u_xlat0 = u_xlat0 + hlslcc_mtx4x4unity_MatrixVP[3];
                gl_Position = u_xlat0;
                vs_TEXCOORD1 = u_xlat0.z * unity_FogParams.z + unity_FogParams.w;
                vs_TEXCOORD0.xy = in_TEXCOORD0.xy;
                return;
            }
            """;
        const string fragment = """
            precision highp float;
            UNITY_LOCATION(0) uniform mediump sampler2D _MainTex;
            in mediump vec2 vs_TEXCOORD0;
            in highp float vs_TEXCOORD1;
            layout(location = 0) out mediump vec4 SV_Target0;
            mediump vec4 u_xlat16_0;
            float u_xlat1;
            void main()
            {
                u_xlat16_0 = texture(_MainTex, vs_TEXCOORD0.xy);
                u_xlat1 = u_xlat16_0.w * vs_TEXCOORD1;
                SV_Target0.xyz = u_xlat16_0.xyz * vec3(0.5, 0.5, 0.5) + 0.25;
                SV_Target0.w = u_xlat1;
                return;
            }
            """;
        const string program = $"#ifdef VERTEX\n#version 300 es\n{vertex}\n#endif\n#ifdef FRAGMENT\n#version 300 es\n{fragment}\n#endif\n";

        ShaderPrecision precision = new(fragment);
        Require(precision.Line("SV_Target0.xyz = u_xlat16_0.xyz * vec3(0.5, 0.5, 0.5) + 0.25;") == "SV_Target0.xyz = u_xlat16_0.xyz * mvec3(0.5, 0.5, 0.5) + mfloat(0.25);", "mediump 语句的字面量应为半精度");
        Require(precision.Line("u_xlat1 = u_xlat16_0.w * vs_TEXCOORD1;") == "u_xlat1 = rs_f(u_xlat16_0.w) * vs_TEXCOORD1;", "highp 语句应先提升半精度的值");
        Require(precision.Line("u_xlat1 = dot(u_xlat16_0.xyz, vec3(0.5, 0.5, 0.5));") == "u_xlat1 = dot(u_xlat16_0.xyz, mvec3(0.5, 0.5, 0.5));", "dot 应按参数的精度计算");

        static PassSamplers Samplers(params (string[] Keywords, string[] States)[] reads) => new() { Reads = { [('F', "_MainTex")] = [.. reads] } };
        static string Metal(string program, PassSamplers? samplers = null, bool cullOff = false) => MetalShader.Convert(program, cullOff, samplers);
        static bool Rejects(string program, PassSamplers? samplers = null) { try { Metal(program, samplers); return false; } catch (InvalidDataException) { return true; } }
        const string clamped = "rs_tex(_MainTex, sampler_LinearClamp, vs_TEXCOORD0.xy)", both = "rs_gldepth = true; rs_main();";
        string metal = Metal(program, Samplers(([], ["sampler_LinearClamp"])));
        Require(metal.Contains("SamplerState sampler_LinearClamp;") && metal.Contains(clamped), "应按记录的采样状态读取");
        Require(metal.Contains("u_xlat16_0.xyz * min16float3(0.5, 0.5, 0.5) + ((min16float)(0.25))"), "半精度应写成 min16float");
        Require(metal.Contains("#pragma vertex rs_vert\n#pragma fragment rs_frag\n") && metal.Contains("Texture2D<min16float4> _MainTex;"), "应声明入口和半精度的贴图");
        Require(metal.Contains("rs_gldepth ? float4(c.xy, c.w - 2.0 * c.z, c.w) : c;")
            && Metal(program.Replace("unity_MatrixVP", "unity_ObjectToWorld")).Contains("in_POSITION0.yyyy * transpose(unity_ObjectToWorld)[1]"), "矩阵应转置后取行，只有裁剪矩阵区分两种深度");
        Require(Metal(program.Replace("texture(_MainTex, vs_TEXCOORD0.xy)", "texture(_MainTex, max(fract(vs_TEXCOORD0.xy), vec2(0.0, 0.0)))")).Contains("max(frac(vs_TEXCOORD0.xy), "), "嵌套调用的内层也应改写");
        Require(metal.Contains("rs_gldepth = false; rs_main();") && metal.Contains(both), "由裁剪深度推算雾的程序应运行两次");
        Require(!Metal(program.Replace("unity_FogParams", "_Params")).Contains(both), "不推算距离的程序只应运行一次");
        Require(Metal(program).Contains("rs_tex(_MainTex, sampler_MainTex, vs_TEXCOORD0.xy)"), "没有记录时应使用贴图自身的状态");
        string keyword = "#pragma multi_compile _ _BLUR\n" + program;
        Require(Metal(keyword, Samplers(([], ["own"]), (["_BLUR"], ["sampler_LinearClamp"])))
            .Contains("#if defined(_BLUR)\n#define rs_site0 sampler_LinearClamp\n#else\n#define rs_site0 sampler_MainTex\n#endif"), "采样状态应随关键字变化");
        Require(Rejects(program, Samplers(([], ["own", "sampler_LinearClamp"]))), "应拒绝次数不符的采样记录");
        Require(Rejects(program.Replace("_MainTex", "_Other"), Samplers(([], ["sampler_LinearClamp"]))), "应拒绝没有对应读取的采样记录");
        Require(Rejects(program.Replace("texture(", "textureNew(")) && Rejects(program.Replace("precision highp float;", "attribute vec4 color;"))
            && Rejects(program.Replace("precision highp float;", "#ifdef _UNKNOWN\n#endif")), "应拒绝无法识别的语法");

        const string depth = "o.gl_Position.z = (o.gl_Position.w - o.gl_Position.z) * 0.5;", flip = "o.gl_Position.y = -o.gl_Position.y;", mirror = "gl_VertexID ^= 1; rs_main();";
        string screen = program.Replace("hlslcc_mtx4x4unity_MatrixVP", "Rows"), blit = screen.Replace("_MainTex", "_BlitTexture");
        Require(Metal(screen) is var still && still.Contains(depth) && !still.Contains(flip) && Metal(screen, cullOff: true).Contains(flip) && !metal.Contains(depth), "全屏 Pass 应换算深度，只在 Cull Off 时翻转画面");
        Require(Metal(blit).Contains("rs_tex(_BlitTexture, sampler_LinearClamp, ") && Rejects(blit, new()), "全屏 Pass 的来源贴图应按线性钳制读取，采样记录中缺少它时应拒绝");
        // 图集中的一块：位置由脚本给出，翻转的应是纹理坐标。
        string corner = screen.Replace("in highp vec4 in_POSITION0;", "in highp vec4 in_POSITION0;\nuniform highp vec4 _Rect;")
            .Replace("gl_Position = u_xlat0;", "gl_Position.xy = vec2(float(uint(gl_VertexID) >> 1u), 0.5) * _Rect.xy + _Rect.zw;");
        Require(Metal(corner, cullOff: true) is var placed && placed.Contains(depth) && placed.Contains(mirror) && !placed.Contains(flip), "由脚本给出位置的四边形不应翻转画面");
        Require(Rejects(corner.Replace(" >> 1u", " & 1u")), "由脚本给出位置而写法不明时应拒绝");
        string mixed = Metal(keyword.Replace("gl_Position = u_xlat0;", "\n#if defined(_BLUR)\ngl_Position = in_POSITION0;\n#else\ngl_Position = u_xlat0;\n#endif"));
        Require(mixed.Contains("#else\n#define RS_MATRIX 1\n") && mixed.Contains("#ifndef RS_MATRIX\n") && mixed.Contains(depth), "全屏与矩阵两种写法并存时应逐变体换算");

        var (source, vulkan) = (Encoding.UTF8.GetBytes(program), VulkanBlob());
        var (text, issues) = Generate(source, vulkan);
        string[] parts = text.Split("SubShader {");
        Require(parts.Length == 3 && parts[1].Contains("HLSLPROGRAM\n#pragma only_renderers metal\n") && parts[2].Contains("GLSLPROGRAM\n"), "Metal 版应紧接在 GLSL 版之前");
        Require(parts[1].Contains(clamped), "应从 SMOL-V 读出采样状态");
        Require(parts[1].Contains("HLSLPROGRAM\n" + metal + "\nENDHLSL\n"), "程序段应完整写出");
        Require(!parts[1].Contains("Name \"Empty\"") && parts[2].Contains("Name \"Empty\"") && parts.Skip(1).All(p => p.Contains("UsePass \"Other/BASE\"")), "Metal 版应省去没有程序的 Pass");
        Require(issues.Count == 1 && issues[0], "只有未恢复的 GLSL 程序算错误");
        Require(Generate(Encoding.UTF8.GetBytes(screen), vulkan).Text.Contains(flip), "Cull Off 的全屏 Pass 应翻转画面");
        vulkan[^1] ^= 1;
        (text, issues) = Generate(source, vulkan);
        Require(text.Contains("rs_tex(_MainTex, sampler_MainTex, vs_TEXCOORD0.xy)") && issues.Order().SequenceEqual([false, true]), "Vulkan 数据损坏时应按没有该程序处理");
        (text, issues) = Generate(Encoding.UTF8.GetBytes(program.Replace("texture(", "textureNew(")), VulkanBlob());
        Require(text.Split("SubShader {").Length == 2 && text.Contains("GLSLPROGRAM") && issues.Order().SequenceEqual([false, true]), "全部转换失败时不应写 Metal 版");
        (text, issues) = Generate(Encoding.UTF8.GetBytes(program.Replace("precision highp float;", "#extension GL_OES_EGL_image_external : require")), VulkanBlob());
        Require(text.Split("SubShader {").Length == 2 && text.Contains("GLSLPROGRAM") && issues.Order().SequenceEqual([false, true]), "外部图像的程序不应有 Metal 版");
    }

    static byte[] Bytes(Action<BinaryWriter> write) { using MemoryStream bytes = new(); using BinaryWriter writer = new(bytes); write(writer); writer.Flush(); return bytes.ToArray(); }
    static byte[] Text(string text) => [.. BitConverter.GetBytes(text.Length), .. Encoding.UTF8.GetBytes(text), .. new byte[-text.Length & 3]];

    // 依次为一个只含顶点和片元模块的 Vulkan 程序及其参数块。
    static byte[] VulkanBlob()
    {
        static byte[] Module(int size, string code) => [.. "LOMS"u8, .. new byte[16], .. BitConverter.GetBytes(size), .. Convert.FromHexString(code)];
        // 顶点模块只有入口；片元模块经（组 0, 位置 3）的采样器读取（组 0, 位置 2）的贴图。
        byte[] vertex = Module(40, "CF0E0001EDC2A5F30600");
        byte[] fragment = Module(308, """
            CF0E0401EDC2A5F30600 100E2200 10002102 10022200 10002103 A6020420 890302020100000001003E02 00039A02023E0200053904020039060200
            AB0202030103020601050206 C60A09020A0000000B000000 C70A02020216
            """.ReplaceLineEndings("").Replace(" ", ""));
        byte[] program = Bytes(w =>
        {
            foreach (int value in new[] { 0, vertex.Length, vertex.Length, fragment.Length }) w.Write(value);
            w.Write(new byte[172 - 16]); w.Write(vertex); w.Write(fragment);
        });
        byte[] parameters = Bytes(w =>
        {
            w.Write(202012090); w.Write(0); w.Write(2);
            w.Write(Text("_MainTex")); foreach (int value in new[] { 0, 2, -1, 2 }) w.Write(value);
            w.Write(Text("sampler_LinearClamp")); foreach (int value in new[] { 4, 3, 0x55 }) w.Write(value);
        });
        return Entries(program, parameters);
    }

    static byte[] Entries(params byte[][] entries) => Bytes(w =>
    {
        int offset = 4 + entries.Length * 12;
        w.Write(entries.Length);
        foreach (var entry in entries) { w.Write(offset); w.Write(entry.Length); w.Write(0); offset += entry.Length; }
        foreach (var entry in entries) w.Write(entry);
    });

    // 三个 Pass：没有程序的、UsePass、带 GLES3 与 Vulkan 程序的。
    static (string Text, List<bool> Issues) Generate(byte[] source, byte[] vulkan)
    {
        static Value V(string name, object data) => new(new("test", name), data);
        static Value L(string name, params Value[] items) => V(name, items);
        static Value Zero(Schema schema) => new(schema, schema.Type == "string" ? "" : schema.Element is not null ? Array.Empty<Value>() : schema.Children.Length > 0 ? schema.Children.Select(Zero).ToArray() : 0);
        static Value Pass(string name, int type, params int[] programs) => L("data", V("m_Type", type), V("m_UseName", "Other/BASE"), Zero(Schemas.Native["SerializedShaderState"]).Set("m_Name", name),
            L("progVertex", L("m_PlayerSubPrograms", L("", programs.Select(p => L("", V("m_GpuProgramType", p), V("m_BlobIndex", 0), L("m_KeywordIndices"))).ToArray())),
                L("m_ParameterBlobIndices", L("", programs.Select(_ => V("", 1)).ToArray()))));
        byte[] gles = Entries(Bytes(w => { w.Write(new byte[24]); w.Write(0); w.Write(source.Length); w.Write(source); }));
        Value Row(string name, params int[] values) => L(name, values.Select(v => L("", L("", V("", v)))).ToArray());
        var shader = L("shader", L("m_ParsedForm", V("m_Name", "Test"), V("m_FallbackName", ""), L("m_PropInfo", L("m_Props")), L("m_KeywordNames"),
                L("m_SubShaders", L("", L("m_Tags", L("tags")), V("m_LOD", 0), L("m_Passes", Pass("Empty", 0), Pass("", 1), Pass("Main", 0, 4, 25))))),
            L("platforms", V("", 9), V("", 18)), Row("offsets", 0, gles.Length), Row("compressedLengths", gles.Length, vulkan.Length), Row("decompressedLengths", gles.Length, vulkan.Length),
            V("compressedBlob", (byte[])[.. gles, .. vulkan]));
        List<bool> issues = [];
        return (Shader.Generate(shader, (_, error) => issues.Add(error)), issues);
    }

    public static int Controllers(string input, string directory)
    {
        using Apk apk = new(input);
        Output output = new(directory);
        Resources resources = new(apk, null);
        Project project = new(output, null!, null!, new());
        var files = resources.Open(resources.Units[0]);
        project.Scan(files);
        int total = 0;
        foreach (var file in files)
        foreach (var document in (project.Documents.GetValueOrDefault(file.Name) ?? []).Where(d => d.ClassId == 91))
        {
            try
            {
                var original = file.Read(file.Objects.First(i => i.Id == document.Main));
                var converted = new Controllers(original, document, reason => output.Note("控制器", document.Path, reason, true)).Convert();
                Yaml yaml = new(pointer => project.Reference(file, document, pointer));
                foreach (var item in converted) yaml.Document(item.ClassId, item.Id, item.Value.Schema, item.Value);
                output.Write(document.Path, yaml.ToString());
                total++;
            }
            catch (Exception error) { output.Note("控制器", document.Path, error.ToString(), true); Console.WriteLine(document.Path + ": " + error.Message); }
        }
        output.Report("resources");
        Console.WriteLine($"控制器 {total}，错误 {output.Errors}");
        return output.Errors == 0 ? 0 : 1;
    }

    public static int Textures(string input, string directory)
    {
        using Apk apk = new(input);
        Output output = new(directory);
        Resources resources = new(apk, null);
        Project project = new(output, null!, null!, new());
        var files = resources.Open(resources.Units[0]);
        project.Scan(files);
        project.PrepareTextures();
        foreach (var document in project.Documents.Values.SelectMany(d => d).Where(d => d.Texture is not null))
        {
            try { ReSekai.Textures.Write(document, resources, output); }
            catch (Exception error) { output.Note("纹理", document.Path, error.ToString(), true); Console.WriteLine(document.Path + ": " + error.Message); }
        }
        output.Finish();
        output.Report("resources");
        Console.WriteLine($"纹理文件 {output.Files}，错误 {output.Errors}");
        return output.Errors == 0 ? 0 : 1;
    }

    public static int Shaders(string input, string directory)
    {
        using Apk apk = new(input);
        Output output = new(directory);
        Resources resources = new(apk, null);
        int total = 0, generated = 0, metal = 0;
        // 与着色器放在同一目录，整个目录的内容可以直接放进 Assets。
        Shader.WriteInclude(output, Path.GetFileName(MetalShader.Include));
        foreach (var file in resources.Open(resources.Units[0]))
        foreach (var item in file.Objects.Where(o => file.Types[o.Type].ClassId == 48))
        {
            Value value = file.Read(item);
            string name = value["m_ParsedForm"]["m_Name"].Text;
            total++;
            try
            {
                string source = Shader.Generate(value, (reason, error) => output.Note("Shader", name, reason, error));
                if (source.Contains("GLSLPROGRAM")) generated++;
                if (source.Contains("HLSLPROGRAM")) metal++;
                output.Write($"{Output.Safe(name.Replace('/', '_'))}_{file.Name}_{item.Id}.shader", source);
            }
            catch (Exception error) { output.Note("读取", name, error.ToString(), true); Console.WriteLine(name + ": " + error.Message); }
            if (total % 25 == 0) Console.WriteLine($"Shader {total}，含程序 {generated}");
        }
        output.Report("resources");
        Console.WriteLine($"Shader {generated}/{total}，含 Metal 版 {metal}，问题 {output.Errors}");
        return generated > 0 ? 0 : 1;
    }
}
