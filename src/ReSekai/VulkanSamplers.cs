// SMOL-V 的解码步骤和操作码表来源：github.com/aras-p/smol-v。
using System.Text;

namespace ReSekai;

// 一个 Pass 里各贴图的采样状态：（阶段 'V'/'F', 贴图名）→ 每个变体（已排序关键字）按程序顺序的状态名。
// 状态名是 "own"（贴图自己的状态）或 "sampler_LinearClamp" 之类，同一组关键字只出现一次。
sealed class PassSamplers
{
    public Dictionary<(char Stage, string Texture), List<(string[] Keywords, string[] States)>> Reads { get; } = [];
}

// OpenGL ES 没有写在着色器里的采样状态（SamplerState sampler_LinearClamp），一律使用贴图自己的状态，GLSL 中也看不出差别。
// 同一个 Shader 对象还带有 Vulkan 程序，其中有完整记录：参数块给出贴图名和采样器状态，SPIR-V 给出哪张贴图经哪个采样器读取。
static class VulkanSamplers
{
    const int Platform = 18, ProgramType = 25, BlobVersion = 202012090;

    // 键是（SubShader 序号, Pass 序号），UsePass 和 GrabPass 也占序号，每个 Pass 都有一项；没有 Vulkan 平台时返回 null。
    public static Dictionary<(int SubShader, int Pass), PassSamplers>? Read(Value shader)
    {
        if (shader["platforms"].Elements.All(v => v.Number != Platform)) return null;
        byte[][] segments = Shader.Segments(shader, Platform);
        var form = shader["m_ParsedForm"];
        string[] names = form["m_KeywordNames"].Items.Select(v => v.Text).ToArray();
        Dictionary<(int, int), PassSamplers> result = [];
        foreach (var (s, sub) in form["m_SubShaders"].Items.Index())
        foreach (var (p, pass) in sub["m_Passes"].Items.Index())
        {
            var samplers = result[(s, p)] = new();
            // 一个 Vulkan 程序包含全部阶段，只登记在 progVertex 下。
            var tiers = pass["progVertex"]["m_PlayerSubPrograms"].Items;
            var blocks = pass["progVertex"]["m_ParameterBlobIndices"].Items;
            HashSet<string> seen = [];
            if (tiers.Length != blocks.Length) throw new InvalidDataException("Shader 参数块与程序数量不符");
            foreach (var (tier, block) in tiers.Zip(blocks))
            {
                var parameters = block.Elements;
                if (tier.Items.Length != parameters.Length) throw new InvalidDataException("Shader 参数块与程序数量不符");
                foreach (var (program, parameter) in tier.Items.Zip(parameters))
                {
                    if (program["m_GpuProgramType"].Number != ProgramType) continue;
                    string[] keywords = program["m_KeywordIndices"].Elements.Select(v => names[v.Number]).Order(StringComparer.Ordinal).ToArray();
                    // 内置着色器的各硬件档位重复登记同一批程序；与 GLES 一侧相同，一组关键字只取最先出现的一个。
                    if (keywords.Any(Shader.Stereo.Contains) || !seen.Add(string.Join(' ', keywords))) continue;
                    var reads = Program(Shader.Blob(segments, checked((int)program["m_BlobIndex"].Number)), Shader.Blob(segments, checked((int)parameter.Number)));
                    foreach (var read in reads.GroupBy(r => (r.Stage, r.Texture), r => r.State))
                    {
                        if (!samplers.Reads.TryGetValue(read.Key, out var variants)) samplers.Reads[read.Key] = variants = [];
                        variants.Add((keywords, read.ToArray()));
                    }
                }
            }
        }
        return result;
    }

    static IEnumerable<(char Stage, string Texture, string State)> Program(byte[] program, byte[] parameters)
    {
        var (textures, samplers) = Parameters(parameters);
        foreach (var (stage, code) in Modules(program))
        foreach (var (texture, sampler) in Reads(code))
        {
            // 参数块没有列出的贴图无从命名。
            if (!textures.TryGetValue(texture, out var known)) continue;
            string? state = null;
            // 采样器不是写在着色器里的，就只能是这张贴图自己的；GLSL 表达不了借用另一张贴图的采样器。
            if (sampler is { } slot && !samplers.TryGetValue(slot, out state) && (known.Sampler == -1 || (known.Sampler & 0xffff) != slot.Binding))
                throw new InvalidDataException($"{known.Name} 经另一张贴图的采样器读取");
            yield return (stage, known.Name, state ?? "own");
        }
    }

    static (Dictionary<(int Set, int Binding), (string Name, int Sampler)> Textures, Dictionary<(int Set, int Binding), string> Samplers) Parameters(byte[] bytes)
    {
        Binary reader = new(bytes);
        string Text() { string text = Encoding.UTF8.GetString(reader.Take(reader.Count())); reader.Align(); return text; }
        void Members() { for (int n = reader.Count(); n > 0; n--) { Text(); reader.Take(24); } }
        (int, int) Slot() { int index = reader.Int(); return (index >> 16 & 0xff, index & 0xffff); }
        if (reader.Int() != BlobVersion) throw new InvalidDataException("Vulkan 参数块版本不符");
        for (int buffers = reader.Count(); buffers > 0; buffers--)
        {
            Text(); reader.Int(); Members();
            for (int structs = reader.Count(); structs > 0; structs--) { Text(); reader.Take(12); Members(); }
        }
        Dictionary<(int, int), (string, int)> textures = []; Dictionary<(int, int), string> samplers = [];
        for (int resources = reader.Count(); resources > 0; resources--)
        {
            string name = Text();
            switch (reader.Int())
            {
                case 0: textures[Slot()] = (name, reader.Int()); reader.Int(); break;
                case 1 or 2 or 3: reader.Take(8); break;
                case 4: samplers[Slot()] = State(reader.Int()); break;
                case var kind: throw new InvalidDataException($"Vulkan 参数类型 {kind}");
            }
        }
        if (reader.Remaining != 0) throw new InvalidDataException($"Vulkan 参数块剩余 {reader.Remaining} 字节");
        return (textures, samplers);
    }

    // 低两位是过滤方式，其后 U、V、W 的环绕方式各占两位。各轴环绕不同、带比较或各向异性的状态在 HLSL 中也有名字，但没有样本可以核对编码，因此不转换。
    static string State(int packed)
    {
        int filter = packed & 3, wrap = packed >> 2 & 3;
        if (filter == 3 || packed >> 2 != wrap * 0b010101) throw new NotSupportedException($"采样状态 0x{packed:x}");
        return "sampler_" + new[] { "Point", "Linear", "Trilinear" }[filter] + new[] { "Repeat", "Clamp", "Mirror", "MirrorOnce" }[wrap];
    }

    static List<(char Stage, List<uint[]> Code)> Modules(byte[] program)
    {
        const int header = 172;
        List<(char, List<uint[]>)> result = [];
        int first = program.AsSpan().IndexOf("LOMS"u8);
        if (first < 0) return result;
        if (first < header) throw new InvalidDataException("Vulkan 程序头不完整");
        // 首个模块之前固定位置是两组（偏移, 长度），顶点在前、片元在后；偏移最小的就是首个模块。
        Binary table = new(program, offset: first - header);
        var stages = new[] { (Name: 'V', Model: 0u, Offset: table.Int(), Length: table.Int()), (Name: 'F', Model: 4u, Offset: table.Int(), Length: table.Int()) }.Where(s => s.Length != 0).ToArray();
        if (stages.Length == 0) throw new InvalidDataException("Vulkan 程序没有顶点和片元阶段");
        int start = first - stages.Min(s => s.Offset);
        foreach (var stage in stages)
        {
            Binary reader = new(program, offset: checked(start + stage.Offset), length: stage.Length);
            var code = Decode(reader);
            // 解码后恰好用完登记的长度，才能证明每条指令都按写入时的格式读出。
            if (reader.Remaining != 0) throw new InvalidDataException($"SMOL-V 模块剩余 {reader.Remaining} 字节");
            if (code.Find(x => x[0] == EntryPoint)?[1] != stage.Model) throw new InvalidDataException("SPIR-V 入口阶段不符");
            result.Add((stage.Name, code));
        }
        return result;
    }

    const int EntryPoint = 15, TypeImage = 25, TypeSampler = 26, TypeSampledImage = 27, TypePointer = 32, Variable = 59, Load = 61, AccessChain = 65,
        Decorate = 71, MemberDecorate = 72, VectorShuffle = 79, SampledImage = 86, CompactShuffle = 13;
    const uint Binding = 33, DescriptorSet = 34;

    // SMOL-V 把常用操作码与小编号互换，使其与长度一起放进一个字节。
    static readonly Dictionary<int, int> Swapped = new[] { (71, 0), (61, 1), (62, 2), (65, 3), (79, 4), (72, 7), (248, 8), (59, 9), (133, 10), (129, 11), (32, 14), (127, 15) }
        .SelectMany(p => new[] { p, (p.Item2, p.Item1) }).ToDictionary();
    // 各操作码在结果之后有几个操作数存为相对结果编号的差值，其余操作数是变长整数还是原始字；未列出的是 (0, false)。
    static readonly Dictionary<int, (int Relative, bool Packed)> Operands = new[]
    {
        (0, true, "3 8 12 14-17 19-39 41 42 45 54 59 65 71 72 246 247"), (1, true, "61 77 81 249"), (2, true, "13 62 78 79 82 87 88 91 92 95 98"),
        (3, true, "89 90 93 94 96 97 99 250"), (1, false, "83 84 100-107 109-124 126 127 154-159 168 200 204 205 207-209"),
        (2, false, "128-153 160-167 170-191 194-199"), (3, false, "169 202 203"), (4, false, "201"), (9, false, "44 51 57 80")
    }.SelectMany(row => Codes(row.Item3).Select(op => (op, (row.Item1, row.Item2)))).ToDictionary();
    static readonly HashSet<int> NoResult = [.. Codes("0 2-6 8 10 14-17 39 56 62-64 71 72 74-76 99 218-221 224 225 228 246 247 249-257 317 330 331")];
    static readonly HashSet<int> NoType = [.. NoResult, .. Codes("7 11 19-38 73 248")];
    static IEnumerable<int> Codes(string ranges) => ranges.Split(' ').Select(r => r.Split('-').Select(int.Parse).ToArray()).SelectMany(r => Enumerable.Range(r[0], r[^1] - r[0] + 1));

    // 每条指令是操作码及其后的字。成员修饰与压缩换位的分量对采样没有用处，只计长度，不还原。
    static List<uint[]> Decode(Binary reader)
    {
        uint Varint() { uint value = 0; for (int shift = 0; ; shift += 7) { byte part = reader.Byte(); value |= (uint)(part & 127) << shift; if (part < 128) return value; } }
        uint Signed() { uint value = Varint(); return value >> 1 ^ (0 - (value & 1)); }
        if (!reader.Take(4).SequenceEqual("LOMS"u8)) throw new InvalidDataException("不是 SMOL-V 模块");
        reader.Take(16);
        int size = reader.Int(), total = 20;
        uint id = 0, decorated = 0;
        List<uint[]> code = [];
        while (total < size)
        {
            uint head = Varint();
            int length = (int)(head >> 20 << 4 | head >> 4 & 15) + 1, op = (int)(head >> 4 & 0xfff0 | head & 15);
            op = Swapped.GetValueOrDefault(op, op);
            bool compact = op == CompactShuffle;
            // 这些指令的长度减去了必有的字数，以便放进四位。
            length += op switch { VectorShuffle or CompactShuffle => 4, Decorate => 2, Load or AccessChain => 3, _ => 0 };
            if (compact) op = VectorShuffle;
            List<uint> words = [(uint)op];
            if (!NoType.Contains(op)) words.Add(Varint());
            if (!NoResult.Contains(op)) words.Add(id += Signed());
            if (op is Decorate or MemberDecorate) words.Add(decorated += Signed());
            if (op == MemberDecorate)
            {
                // 同一类型的成员修饰合并存放；常见种类的字数固定，其余由数据给出。
                for (int members = reader.Byte(); members > 0; members--)
                {
                    Varint();
                    uint extra = Varint() switch { 0 or 2 or 3 or 4 or 5 => 0, >= 29 and <= 37 => 1, _ => Varint() };
                    for (uint i = 0; i < extra; i++) Varint();
                    total += 4 * (4 + (int)extra);
                }
                continue;
            }
            var (relative, packed) = Operands.GetValueOrDefault(op);
            for (; relative > 0 && words.Count < length; relative--) words.Add(id - Signed());
            if (compact && length <= 9) reader.Byte();
            else while (words.Count < length) words.Add(packed ? Varint() : reader.U32());
            code.Add(words.ToArray());
            total += 4 * length;
        }
        return total == size ? code : throw new InvalidDataException($"SPIR-V 长度 {total}，应为 {size}");
    }

    // 按程序顺序列出每条采样指令的贴图与采样器位置；采样器为 null 表示贴图与采样器合为一体，即贴图自己的状态。
    static IEnumerable<((int Set, int Binding) Texture, (int Set, int Binding)? Sampler)> Reads(List<uint[]> code)
    {
        Dictionary<(uint Id, uint Kind), uint> decorations = [];
        Dictionary<uint, uint[]> types = [];
        Dictionary<uint, uint> variables = [], loads = [], chains = [];
        Dictionary<uint, (uint Image, uint Sampler)> pairs = [];
        foreach (var x in code)
            switch (x[0])
            {
                case Decorate when x.Length > 3: decorations[(x[1], x[2])] = x[3]; break;
                case >= 19 and <= 33: types[x[1]] = x; break;
                case Variable: variables[x[2]] = x[1]; break;
                case Load: loads[x[2]] = x[3]; break;
                case AccessChain: chains[x[2]] = x[3]; break;
                case SampledImage: pairs[x[2]] = (x[3], x[4]); break;
            }
        (int, int) Slot(uint loaded, uint kind)
        {
            uint source = loads.GetValueOrDefault(loaded), variable = chains.GetValueOrDefault(source, source);
            if (types.TryGetValue(variables.GetValueOrDefault(variable), out var pointer) && pointer is [TypePointer, _, _, var target]
                && types.TryGetValue(target, out var type) && type[0] == kind
                && decorations.TryGetValue((variable, DescriptorSet), out uint set) && decorations.TryGetValue((variable, Binding), out uint binding)) return ((int)set, (int)binding);
            throw new InvalidDataException($"SPIR-V 编号 {loaded} 不是类型 {kind} 的资源");
        }
        foreach (var x in code)
            if (x[0] is >= 87 and <= 94 or 96 or 97)
                yield return pairs.TryGetValue(x[3], out var pair) ? (Slot(pair.Image, TypeImage), Slot(pair.Sampler, TypeSampler)) : (Slot(x[3], TypeSampledImage), null);
    }
}
