// 由 GLES3 程序转换出的 Metal 程序共用的函数，见 ReSekai 的 MetalShader.cs。
#ifndef RESEKAI_METAL_INCLUDED
#define RESEKAI_METAL_INCLUDED
#define rs_mod(x, y) ((x) - (y) * floor((x) / (y)))
#define lessThan(a, b) ((a) < (b))
#define lessThanEqual(a, b) ((a) <= (b))
#define greaterThan(a, b) ((a) > (b))
#define greaterThanEqual(a, b) ((a) >= (b))
#define equal(a, b) ((a) == (b))
#define notEqual(a, b) ((a) != (b))
#ifndef UNITY_RUNTIME_INSTANCING_ARRAY_SIZE
#define UNITY_RUNTIME_INSTANCING_ARRAY_SIZE 250
#endif
float4 rs_pad(float v) { return float4(v, 0, 0, 0); } float4 rs_pad(float2 v) { return float4(v, 0, 0); } float4 rs_pad(float3 v) { return float4(v, 0); } float4 rs_pad(float4 v) { return v; }
int4 rs_pad(int v) { return int4(v, 0, 0, 0); } int4 rs_pad(int2 v) { return int4(v, 0, 0); } int4 rs_pad(int3 v) { return int4(v, 0); } int4 rs_pad(int4 v) { return v; }
uint4 rs_pad(uint v) { return uint4(v, 0, 0, 0); } uint4 rs_pad(uint2 v) { return uint4(v, 0, 0); } uint4 rs_pad(uint3 v) { return uint4(v, 0); } uint4 rs_pad(uint4 v) { return v; }
float4 rs_tex(Texture2D t, SamplerState s, float2 c) { return t.Sample(s, c); }
float4 rs_tex(Texture3D t, SamplerState s, float3 c) { return t.Sample(s, c); }
float4 rs_tex(TextureCube t, SamplerState s, float3 c) { return t.Sample(s, c); }
float4 rs_tex(Texture2DArray t, SamplerState s, float3 c) { return t.Sample(s, c); }
float rs_tex(Texture2D t, SamplerComparisonState s, float3 c) { return t.SampleCmpLevelZero(s, c.xy, c.z); }
float rs_tex(TextureCube t, SamplerComparisonState s, float4 c) { return t.SampleCmpLevelZero(s, c.xyz, c.w); }
float rs_tex(Texture2DArray t, SamplerComparisonState s, float4 c) { return t.SampleCmpLevelZero(s, c.xyz, c.w); }
float4 rs_texb(Texture2D t, SamplerState s, float2 c, float b) { return t.SampleBias(s, c, b); }
float4 rs_texb(Texture3D t, SamplerState s, float3 c, float b) { return t.SampleBias(s, c, b); }
float4 rs_texb(TextureCube t, SamplerState s, float3 c, float b) { return t.SampleBias(s, c, b); }
float4 rs_texb(Texture2DArray t, SamplerState s, float3 c, float b) { return t.SampleBias(s, c, b); }
float4 rs_texl(Texture2D t, SamplerState s, float2 c, float l) { return t.SampleLevel(s, c, l); }
float4 rs_texl(Texture3D t, SamplerState s, float3 c, float l) { return t.SampleLevel(s, c, l); }
float4 rs_texl(TextureCube t, SamplerState s, float3 c, float l) { return t.SampleLevel(s, c, l); }
float4 rs_texl(Texture2DArray t, SamplerState s, float3 c, float l) { return t.SampleLevel(s, c, l); }
float rs_texl(Texture2D t, SamplerComparisonState s, float3 c, float l) { return t.SampleCmpLevelZero(s, c.xy, c.z); }
float4 rs_fetch(Texture2D t, int2 c, int l) { return t.Load(int3(c, l)); }
float4 rs_fetch(Texture3D t, int3 c, int l) { return t.Load(int4(c, l)); }
float4 rs_fetch(Texture2DArray t, int3 c, int l) { return t.Load(int4(c, l)); }
float4 rs_fetch(Texture2DMS<float4> t, int2 c, int i) { return t.Load(c, i); }
float4 rs_gather0(Texture2D t, SamplerState s, float2 c) { return t.GatherRed(s, c); }
float4 rs_gather1(Texture2D t, SamplerState s, float2 c) { return t.GatherGreen(s, c); }
float4 rs_gather2(Texture2D t, SamplerState s, float2 c) { return t.GatherBlue(s, c); }
float4 rs_gather3(Texture2D t, SamplerState s, float2 c) { return t.GatherAlpha(s, c); }
uint packHalf2x16(float2 v) { return f32tof16(v.x) | (f32tof16(v.y) << 16); }
float2 unpackHalf2x16(uint u) { return float2(f16tof32(u & 0xffffu), f16tof32(u >> 16)); }
int bitfieldInsert(int b, int i, int o, int n) { uint m = n >= 32 ? 0xffffffffu : (((1u << n) - 1u) << o); return int((uint(b) & ~m) | ((uint(i) << o) & m)); }
uint bitfieldInsert(uint b, uint i, int o, int n) { uint m = n >= 32 ? 0xffffffffu : (((1u << n) - 1u) << o); return (b & ~m) | ((i << o) & m); }
uint bitfieldExtract(uint v, int o, int n) { return n >= 32 ? (v >> o) : ((v >> o) & ((1u << n) - 1u)); }
int bitfieldExtract(int v, int o, int n) { return n >= 32 ? (v >> o) : ((v << (32 - o - n)) >> (32 - n)); }
min16float4 rs_tex(Texture2D<min16float4> t, SamplerState s, float2 c) { return t.Sample(s, c); }
min16float4 rs_tex(Texture3D<min16float4> t, SamplerState s, float3 c) { return t.Sample(s, c); }
min16float4 rs_tex(TextureCube<min16float4> t, SamplerState s, float3 c) { return t.Sample(s, c); }
min16float4 rs_tex(Texture2DArray<min16float4> t, SamplerState s, float3 c) { return t.Sample(s, c); }
min16float4 rs_texb(Texture2D<min16float4> t, SamplerState s, float2 c, float b) { return t.SampleBias(s, c, b); }
min16float4 rs_texb(Texture3D<min16float4> t, SamplerState s, float3 c, float b) { return t.SampleBias(s, c, b); }
min16float4 rs_texb(TextureCube<min16float4> t, SamplerState s, float3 c, float b) { return t.SampleBias(s, c, b); }
min16float4 rs_texb(Texture2DArray<min16float4> t, SamplerState s, float3 c, float b) { return t.SampleBias(s, c, b); }
min16float4 rs_texl(Texture2D<min16float4> t, SamplerState s, float2 c, float l) { return t.SampleLevel(s, c, l); }
min16float4 rs_texl(Texture3D<min16float4> t, SamplerState s, float3 c, float l) { return t.SampleLevel(s, c, l); }
min16float4 rs_texl(TextureCube<min16float4> t, SamplerState s, float3 c, float l) { return t.SampleLevel(s, c, l); }
min16float4 rs_texl(Texture2DArray<min16float4> t, SamplerState s, float3 c, float l) { return t.SampleLevel(s, c, l); }
min16float4 rs_fetch(Texture2D<min16float4> t, int2 c, int l) { return t.Load(int3(c, l)); }
min16float4 rs_fetch(Texture3D<min16float4> t, int3 c, int l) { return t.Load(int4(c, l)); }
min16float4 rs_fetch(Texture2DArray<min16float4> t, int3 c, int l) { return t.Load(int4(c, l)); }
min16float4 rs_gather0(Texture2D<min16float4> t, SamplerState s, float2 c) { return t.GatherRed(s, c); }
min16float4 rs_gather1(Texture2D<min16float4> t, SamplerState s, float2 c) { return t.GatherGreen(s, c); }
min16float4 rs_gather2(Texture2D<min16float4> t, SamplerState s, float2 c) { return t.GatherBlue(s, c); }
min16float4 rs_gather3(Texture2D<min16float4> t, SamplerState s, float2 c) { return t.GatherAlpha(s, c); }
min16float4 rs_pad(min16float v) { return min16float4(v, 0, 0, 0); } min16float4 rs_pad(min16float2 v) { return min16float4(v, 0, 0); } min16float4 rs_pad(min16float3 v) { return min16float4(v, 0); } min16float4 rs_pad(min16float4 v) { return min16float4(v); }
float rs_f(min16float v) { return v; } float2 rs_f(min16float2 v) { return v; } float3 rs_f(min16float3 v) { return v; } float4 rs_f(min16float4 v) { return v; }
#endif
