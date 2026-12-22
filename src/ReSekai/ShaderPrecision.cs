using System.Text;
using System.Text.RegularExpressions;

namespace ReSekai;

// None 是字面量和整数，本身没有精度；合并时取最高值。
enum Precision { None, Half, Full }

// GLSL 的 mediump 就是游戏里的 half，转成 HLSL 后必须仍是 half。HLSLcc 每条语句对应一条 GPU 指令，整条按读写双方的最高精度执行；
// HLSL 则逐个运算符决定精度，float3(...) 还会把 half 表达式变成 float。因此函数体要逐行改写：
// - mediump 语句标出字面量和构造函数：vec3(...) 写成 mvec3(...)，0.5 写成 mfloat(0.5)，以后随其他类型一起换成 min16float；
// - highp 语句先提升 mediump 值再使用：rs_f(u_xlat16_1.xyz)。
// 贴图读取的精度取自采样器，dot() 和比较取自操作数，都与赋值目标无关。
sealed class ShaderPrecision(string stage)
{
    enum Kind { Float = 1, Integer, Name, Symbol } // 数值即 Lexer 的分组序号
    enum Shape { Literal, Integer, Name, Member, Index, Constructor, Operation, Choice, Comparison, Assignment, Other }
    readonly record struct Token(Kind Kind, string Text, int Start);
    // Precision 是 GLSL 赋予该节点的精度；First 和 Last 是改写或提升时涉及的首尾记号。
    sealed record Node(Shape Shape, Precision Precision, Node[] Children, int First = -1, int Last = -1);

    public const string Qualifier = @"(?:(highp|mediump|lowp)\s+)?";
    static readonly Regex Declaration = new(@"(?:^|[\s(,;])" + Qualifier + @"(float|[biu]?vec[234]|int|uint|bool)\s+(\w+)\s*(?=[\[;,)=(])", RegexOptions.Multiline);
    static readonly Regex Sampler = new(@"uniform\s+" + Qualifier + @"sampler\w+\s+(\w+)");
    static readonly Regex Lexer = new(@"\G\s*(?:((?:\d+\.\d*|\.\d+)(?:[eE][-+]?\d+)?|\d+[eE][-+]?\d+)|(0[xX][0-9a-fA-F]+u?|\d+u?)|([A-Za-z_]\w*)|(<<=|>>=|\+\+|--|<<|>>|<=|>=|==|!=|&&|\|\||\^\^|[-+*/%&|^]=|[-+*/%<>=!~&|^?:,.()\[\]{};]))");
    static readonly Regex Swizzle = new("^[xyzwrgbastpq]{1,4}$");
    static readonly HashSet<string> Floats = ["float", "vec2", "vec3", "vec4"];
    static readonly HashSet<string> Integers = ["int", "uint", "bool", "ivec2", "ivec3", "ivec4", "uvec2", "uvec3", "uvec4", "bvec2", "bvec3", "bvec4"];
    static readonly string[] Comparisons = ["floatBitsTo", "lessThan", "greaterThan", "equal", "notEqual"];

    readonly Dictionary<(bool Function, string Name), Precision> declared = Declared(stage);
    readonly Dictionary<string, Precision> samplers = Samplers(stage);
    readonly List<Token> tokens = [];
    string source = "";
    int at;
    string?[] edits = [];
    int[] opened = [], closed = [];

    // 同名声明在不同变体里精度可能不同，取较高的一种。
    static Dictionary<(bool, string), Precision> Declared(string stage)
    {
        Dictionary<(bool, string), Precision> result = [];
        foreach (Match match in Declaration.Matches(stage))
        {
            var key = (stage[match.Index + match.Length] == '(', match.Groups[3].Value);
            result[key] = Max(result.GetValueOrDefault(key), Floats.Contains(match.Groups[2].Value) ? Qualified(match) : Precision.None);
        }
        return result;
    }

    static Dictionary<string, Precision> Samplers(string stage)
    {
        Dictionary<string, Precision> result = [];
        foreach (Match match in Sampler.Matches(stage)) result[match.Groups[2].Value] = Max(result.GetValueOrDefault(match.Groups[2].Value), Qualified(match));
        return result;
    }

    public static bool Half(string qualifier) => qualifier is "mediump" or "lowp";
    static Precision Qualified(Match match) => Half(match.Groups[1].Value) ? Precision.Half : Precision.Full;
    static Precision Max(Precision a, Precision b) => a > b ? a : b;
    static Precision Max(Node[] nodes) => nodes.Aggregate(Precision.None, (precision, node) => Max(precision, node.Precision));
    Precision Variable(string name) => declared.GetValueOrDefault((false, name));

    public bool IsFunction(string name) => declared.ContainsKey((true, name));

    public string Line(string line)
    {
        source = line; at = 0; tokens.Clear();
        int position = 0, length = line.TrimEnd().Length;
        while (position < length)
        {
            var match = Lexer.Match(line, position);
            if (!match.Success) throw new InvalidDataException("无法识别的 GLSL 记号：" + line[position..Math.Min(position + 40, line.Length)]);
            var kind = Kind.Float;
            while (!match.Groups[(int)kind].Success) kind++;
            var group = match.Groups[(int)kind];
            tokens.Add(new(kind, group.Value, group.Index));
            position = match.Index + match.Length;
        }
        edits = new string?[tokens.Count]; opened = new int[tokens.Count]; closed = new int[tokens.Count];
        while (at < tokens.Count) Statement();
        StringBuilder text = new(); position = 0;
        for (int i = 0; i < tokens.Count; i++)
        {
            if (edits[i] is null && opened[i] == 0 && closed[i] == 0) continue;
            var token = tokens[i];
            text.Append(line, position, token.Start - position);
            for (int n = 0; n < opened[i]; n++) text.Append("rs_f(");
            text.Append(edits[i] ?? token.Text).Append(')', closed[i]);
            position = token.Start + token.Text.Length;
        }
        return text.Append(line, position, line.Length - position).ToString();
    }

    string? Peek() => at < tokens.Count ? tokens[at].Text : null;
    bool Next(string text)
    {
        if (Peek() != text) return false;
        at++;
        return true;
    }
    string Take(string? expected = null)
    {
        string? text = Peek();
        if (text is null || expected is not null && text != expected) throw new InvalidDataException($"GLSL 语句此处应为 {expected ?? "后续内容"}，实际为 {text ?? "行尾"}：{source.Trim()}");
        at++;
        return text;
    }

    void Statement()
    {
        string? word = Peek();
        switch (word)
        {
            case "{" or "}" or ";" or ":" or ")" or "else" or "break" or "continue" or "discard" or "default" or "do": at++; return;
            case "for":
                // 循环变量是整数，循环头里没有需要处理的精度。
                at++; Take("(");
                for (int depth = 1; depth > 0;) depth += Take() switch { "(" => 1, ")" => -1, _ => 0 };
                return;
            case "if" or "while" or "switch": at++; Take("("); Settle(Comma(), Precision.None); Take(")"); return;
            case "case": at++; Settle(Expression(), Precision.None); return;
            case "return": at++; if (Peek() != ";") Settle(Comma(), Precision.None); return;
            case "highp" or "mediump" or "lowp" or "const": at++; break;
        }
        if (at + 1 >= tokens.Count || tokens[at].Kind != Kind.Name || tokens[at + 1].Kind != Kind.Name) { Settle(Comma(), Precision.None); return; }
        string type = Take(), name = Take();
        if (Next("[")) { Settle(Comma(), Precision.None); Take("]"); }
        if (!Next("=")) return;
        var value = Expression();
        Settle(value, Max(Floats.Contains(type) ? Variable(name) : Precision.None, value.Precision));
    }

    Node Comma()
    {
        var node = Expression();
        while (Next(",")) node = new(Shape.Other, Precision.None, [node, Expression()]);
        return node;
    }

    Node Expression()
    {
        var target = Ternary();
        if (Peek() is not ("=" or "+=" or "-=" or "*=" or "/=" or "%=" or "&=" or "|=" or "^=" or "<<=" or ">>=")) return target;
        at++;
        return new(Shape.Assignment, target.Precision, [target, Expression()]);
    }

    Node Ternary()
    {
        var condition = Binary(0);
        if (!Next("?")) return condition;
        var yes = Expression(); Take(":"); var no = Expression();
        return new(Shape.Choice, Max(yes.Precision, no.Precision), [condition, yes, no]);
    }

    static int Level(string? symbol) => symbol switch
    {
        "||" => 0, "^^" => 1, "&&" => 2, "|" => 3, "^" => 4, "&" => 5, "==" or "!=" => 6, "<" or ">" or "<=" or ">=" => 7,
        "<<" or ">>" => 8, "+" or "-" => 9, "*" or "/" or "%" => 10, _ => -1
    };

    Node Binary(int lowest)
    {
        var left = Unary();
        while (Level(Peek()) is var level && level >= lowest)
        {
            at++;
            Node[] sides = [left, Binary(level + 1)];
            left = level is <= 2 or 6 or 7 ? new(Shape.Comparison, Precision.None, sides) : new(Shape.Operation, Max(sides), sides);
        }
        return left;
    }

    Node Unary()
    {
        if (Peek() is not ("-" or "+" or "!" or "~" or "++" or "--")) return Postfix();
        string symbol = Take(); var operand = Unary();
        return symbol == "!" ? new(Shape.Comparison, Precision.None, [operand]) : new(Shape.Operation, operand.Precision, [operand]);
    }

    Node Postfix()
    {
        int first = at;
        var token = at < tokens.Count ? tokens[at] : default;
        Node node;
        if (Next("(")) { var inner = Comma(); Take(")"); node = new(Shape.Operation, inner.Precision, [inner]); }
        else
        {
            if (token.Kind is not (Kind.Float or Kind.Integer or Kind.Name)) throw new InvalidDataException("无法解析的 GLSL 表达式：" + source.Trim());
            at++;
            node = token.Kind switch
            {
                Kind.Float => new(Shape.Literal, Precision.None, [], first),
                Kind.Integer => new(Shape.Integer, Precision.None, []),
                _ when Peek() == "(" => Call(token.Text, first),
                _ => new(Shape.Name, token.Text is not ("gl_VertexID" or "gl_InstanceID") && token.Text.StartsWith("gl_", StringComparison.Ordinal) ? Precision.Full : Variable(token.Text), [], first, first)
            };
        }
        while (Peek() is "[" or "." or "++" or "--")
            switch (Take())
            {
                case "[": var index = Comma(); Take("]"); node = new(Shape.Index, node.Precision, [node, index], first, at - 1); break;
                case ".": string member = Take(); node = new(Shape.Member, Swizzle.IsMatch(member) ? node.Precision : Variable(member), [node], first, at - 1); break;
            }
        return node;
    }

    Node Call(string name, int first)
    {
        Take("(");
        List<Node> list = [];
        while (Peek() != ")") { list.Add(Expression()); Next(","); }
        Take(")");
        Node[] arguments = list.ToArray();
        if (Floats.Contains(name)) return new(Shape.Constructor, Max(arguments), arguments, first);
        if (Integers.Contains(name)) return new(Shape.Other, Precision.None, arguments);
        if (name.StartsWith("texture", StringComparison.Ordinal) || name.StartsWith("texelFetch", StringComparison.Ordinal))
            return new(Shape.Other, name == "textureSize" ? Precision.None : samplers.GetValueOrDefault(tokens[first + 2].Text, Precision.Full), arguments, first, at - 1);
        if (name is "intBitsToFloat" or "uintBitsToFloat" or "unpackHalf2x16") return new(Shape.Other, Precision.Full, arguments);
        if (Comparisons.Any(prefix => name.StartsWith(prefix, StringComparison.Ordinal))) return new(Shape.Comparison, Precision.None, arguments);
        if (declared.TryGetValue((true, name), out var result)) return new(Shape.Other, result, arguments, first, at - 1);
        // 内置函数取参数的最高精度。
        return new(name == "dot" ? Shape.Comparison : Shape.Operation, Max(arguments), arguments);
    }

    // want 是所在语句要求的精度；没有要求时为 None。
    void Settle(Node node, Precision want)
    {
        var children = node.Children;
        var precision = Max(node.Precision, want);
        switch (node.Shape)
        {
            case Shape.Literal:
                if (want == Precision.Half) edits[node.First] = "mfloat(" + tokens[node.First].Text + ")";
                break;
            case Shape.Name or Shape.Member or Shape.Index:
                if (node.Shape == Shape.Index) Settle(children[1], Precision.None);
                var root = node;
                while (root.Shape is Shape.Member or Shape.Index) root = root.Children[0];
                if (root.Shape == Shape.Other) Settle(root, Precision.None);
                else if (root.Shape != Shape.Name) { Settle(root, want); break; } // (a + b).x、lessThan(a, b).xy
                Widen(node, want);
                break;
            case Shape.Constructor:
                if (precision == Precision.Half) edits[node.First] = "m" + tokens[node.First].Text;
                foreach (var child in children) if (child.Shape != Shape.Literal) Settle(child, precision);
                break;
            case Shape.Operation: foreach (var child in children) Settle(child, precision); break;
            case Shape.Choice: Settle(children[0], Precision.None); Settle(children[1], precision); Settle(children[2], precision); break;
            case Shape.Comparison: foreach (var child in children) Settle(child, Max(children)); break;
            case Shape.Assignment: Settle(children[0], Precision.None); Settle(children[1], Max(node.Precision, children[1].Precision)); break;
            default:
                foreach (var child in children) Settle(child, child.Precision);
                Widen(node, want); // 直接使用的贴图读取或函数结果
                break;
        }
    }

    void Widen(Node node, Precision want)
    {
        if (want != Precision.Full || node.Precision != Precision.Half) return;
        opened[node.First]++; closed[node.Last]++;
    }
}
