module

public import Draft.Core.GateComputedColumn
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.GammaIrreducible2Modes
public import Draft.Core.GateRowsData.GammaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.GammaIrreducible2Rows2

def input0 : Chunk := ⟨22,
      wordBlock 15 60 0xaa81550eb295654acad5adac095853b10762ceca1d953b307694ed2a5ac4b6677052e2a5d52baa7817704ee19ac3378b131c06382c819911722ee4c5ca1b95033056782d015a06b42d689bd13ba3174a16982d335a83352d6a5bd589ab33585ec9dda1bb509c615173c81b9e2b4616a5c ++
      wordBlock 15 60 0xbaa184370c5e21cc731917326264cdcb11990b386e943d2b5a66354deb9ad737b03362e6c8d60dcc3b589732226448ca99983332e6700ce09a34346d68dcd501b35366e6d4cde09c75398275c4eb91e113c6a794af389e753d2d7a84f58a859d133a2a7485291a52c4a6674cda9c05383 ++
      wordBlock 15 9 0x36466e5ce601d5352f4aae75cdad89dcd4⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : GammaIrreducible2Modes.m364.check models[2]! input0=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input1 : Chunk := ⟨24,
      wordBlock 15 60 0xaa815512ac0d652aca95ad2b5b5731af035e46c0958c1b4a96b06d625b31b8297152ea2605dc31b8b131a26380c70b9033222e45dc98b94372a06544cb0b96373056789cf1ba02b40d685ad131a303462ea0cd4b5aa735626accd613b273686ed4461dce309d70dd54c33b90374616a5c ++
      wordBlock 15 60 0xaeed6346ca85a44b4e96ad2d6a5d11c4399337284e70dd30ba6775056a1cd519ae2762eec8cda0bb47587330ed6444ca9997333466700d1b5a74b5296a80d519ac0b66a6d4cde05c60b8ea7582eb89d733c2278d4f389e753d297a5b45d28bb5214a4694ad29625330a6894dd29c054c1 ++
      wordBlock 15 8 0x7742f395e76d0b6a2ad4ddaab85774⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : GammaIrreducible2Modes.m364.check models[2]! input1=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input2 : Chunk := ⟨0,
      wordBlock 15 28 0x55c91e26539cd4a22dc55a0b4b18d031b06b70e4a1cac41ba8e811d827b151b0ac65590ad2583670ec22a445688c9519ca525cd6a⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : GammaIrreducible2Modes.m366.check models[2]! input2=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input3 : Chunk := ⟨1,
      wordBlock 15 31 0x88d157246b68f111e264154832911722ce545cac8971734b48b715682d2c6360d6e1c9441ba8e811d827b151b0ac65590ad2583670ec22b44d6a⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : GammaIrreducible2Modes.m366.check models[2]! input3=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input4 : Chunk := ⟨3,
      wordBlock 15 52 0x3320696cd8f1c14423a84d511a237048ba919523aa5704cea9ec168ec17282ed0cda1b84409889b11ae236c6328d6d1e263d8480a906522ae459ca4a94e72e2e6354cab9a5b3528b4b1c9439588ec13d8ab195642b4960d9c3b08a91192a3394a4b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : GammaIrreducible2Modes.m366.check models[2]! input4=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input5 : Chunk := ⟨7,
      wordBlock 15 35 0xab91672ad1d5ac10dc21d444e8915722ce539cc6a995734b66b4115e22dc55a0b4b18d031b06b70e4a1cac41ba83d51d827b151b0ac660d5c1b3876115a23394d6a⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : GammaIrreducible2Modes.m366.check models[2]! input5=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input6 : Chunk := ⟨8,
      wordBlock 15 33 0x233651e0a66150caa2181eb05aa19b43b3885313a24154d2d9ad045b8ab4169631b06b70e4a20dd41ea8ec13d8a8d85632ac85692c1ab83670ec22b44d6a⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : GammaIrreducible2Modes.m366.check models[2]! input6=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input7 : Chunk := ⟨9,
      wordBlock 15 31 0x70b0ea9299886e110a6235c46d8f6120aa539cc6a9a5b35a08af116e2ad06340c6c1adc41ba8ec13d8a8d85642b4960d5c1b3876115a23394d6a⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : GammaIrreducible2Modes.m366.check models[2]! input7=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input8 : Chunk := ⟨10,
      wordBlock 15 42 0xd4e1d2d46e09175232a4754ab099d53d829585330ae65690c0ab82e50dc21d4446b88db1ec2455ca7398d532ae696cd6822bc45b8ab41696392872b11d827b15642b4960d5c1b3876115a23394d6a⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h8 : GammaIrreducible2Modes.m366.check models[2]! input8=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input9 : Chunk := ⟨11,
      wordBlock 15 45 0x1c143aa485d90cda36047309ad940ca89b51baa66150caa5b55c0ab915ccace55ac102ce07ac17285e10dc227446b68ee522ae459c8f0995735a08af116e2ad05a58c6818d835b87250e5620dd41eaa3622b44d6a⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h9 : GammaIrreducible2Modes.m366.check models[2]! input9=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input10 : Chunk := ⟨12,
      wordBlock 15 40 0x35a86c78e0a205d466a91954cc2ad85a3ab48607ac336876711b627445a88cd51ec2455c8f098d532ae696969631a06360d6e1c943958837507aa3b04f62a36158cab215a4b06ae0d9c3b0⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h10 : GammaIrreducible2Modes.m366.check models[2]! input10=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input11 : Chunk := ⟨13,
      wordBlock 15 46 0xea922244ab09ad946eaa6355b0ab815722d2180d702ce07ac17285e10dc2214c46d89d119aa35b4772905522ae459c8f098d532ae696cd6822bc45b8ab4169631a06360d6e1c943958837507aa8d85642b4962b44d6a⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h11 : GammaIrreducible2Modes.m366.check models[2]! input11=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input12 : Chunk := ⟨21,
      wordBlock 15 35 0x46acc49a33555c8b396235c46d8f1322ae47448f0971732ae6a54d6822dc55a0b4b18d0392872b107aa3a047609ec5590ad25835706ce1d845488ad1192a525cd6a⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h12 : GammaIrreducible2Modes.m366.check models[2]! input12=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input13 : Chunk := ⟨22,
      wordBlock 15 53 0x4ab3265c5c58e161d2d44688d811b824214e629e854782ae055c8b291672ad215ac102ce07ac232866d0dc21d9c4098853182a35b474a8ee51ec2405482a906522ce4784b099a5b352a6b4116e2ad083d51d023b04f62ac85692c1b3876115222b44d6a⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h13 : GammaIrreducible2Modes.m366.check models[2]! input13=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input14 : Chunk := ⟨23,
      wordBlock 15 59 0x6c5951210ed28da53a0ab717162eac63a0ca81c14385873b0e96a13544688cd519b236046e098c5398ad6081db05ca119433686e10ea2214c46d899113a231947728f111e26405482a906523224744ac896132e2e6354d2d9a9535a08b715685642b4960d5c5488ad1192a525cd6a⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h14 : GammaIrreducible2Modes.m366.check models[2]! input14=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input15 : Chunk := ⟨24,
      wordBlock 15 51 0x99955122ba0584846ac98b132e2d28624ce96a234464a8c99232a6b64f60a885690c0b3846511ae236c7898f6120ca455c8b3971731aa655cd2d9a9535a08b715682d2c7250e5623a047609ec5590ad25835706ce1d845488ad1192a525cd6a⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h15 : GammaIrreducible2Modes.m366.check models[2]! input15=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input16 : Chunk := ⟨25,
      wordBlock 15 42 0xa7416ae444888d11b027b055c0ab91672ad6081671026214c4e88c15202a4154832915722ce46448e894952b226354cab9ad045b8ab4169631a07250e5623a047609ec60d9c3b08ad1192a525cd6a⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h16 : GammaIrreducible2Modes.m366.check models[2]! input16=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input17 : Chunk := ⟨26,
      wordBlock 15 43 0x4cb8c499c2c3a5a8cd5232a7b051e0ab815722ce5866d10a6226c46b88db13a2305480a905522ae46448e891e1292a5644c2a98d532ae6969696392872b107aa3a047609ec5590ad2583670ec23254a4b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h17 : GammaIrreducible2Modes.m366.check models[2]! input17=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input18 : Chunk := ⟨27,
      wordBlock 15 56 0x35a874b511a22e0466a8cd91b0237048ca98c5398aa6355c0ab91672ad215ac101ae055c0ed82e505da119433686e11026214c46d89d1182a319466a8e951dca405482a906522ae4744b0998d532ae696cd4a9ad045b8ab4169631a07250e562b215a4b15222b44d6a⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h18 : GammaIrreducible2Modes.m366.check models[2]! input18=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input19 : Chunk := ⟨49,
      wordBlock 15 46 0x34256ad8654cce81b573cac7a42f4968d8d672ad295a5ac29d8d0b4a769ced6a5c93c1b9866f286e548cc9ba36346eea4ad497ac67686ed1dda94c5b99933b217ac4f5aa8d9d791af63624ee4a60ddc89b992b5666adc⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h19 : GammaIrreducible2Modes.m366.check models[2]! input19=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input20 : Chunk := ⟨50,
      wordBlock 15 40 0xd736d5a1ab73d2da7675ad2b5b5711b0236c46e0a5c93c1b9866f266e50dcc15a02b46c68ddd519ac676466d0dda3ac5b999334297642f589eb551b3a4695e46bd8d893b92983775666adc⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h20 : GammaIrreducible2Modes.m366.check models[2]! input20=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input21 : Chunk := ⟨52,
      wordBlock 15 52 0x68dadab9e96d0b3a2ed4ecea18d672ad695adac095853b4a769ced98dc14b927754b02ee11dc8139033286e548cc159937346680ad0b5a26f5066a4bd4b5a96f5466a9cd633b23364e6d0dda3bb5299933b21a36748d2bc8d7b1b1277253226e64a⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h21 : GammaIrreducible2Modes.m366.check models[2]! input21=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input22 : Chunk := ⟨56,
      wordBlock 15 56 0x6d5ce219c603d2da3634ad299b53b0aa8159cab4b56b6ae636342d39dac4b5a96bd2d98dc84b92783730ad619bc5098b1322ee540d0b5a20f44de8c0d18ba36346ee942d2b5a96b52dea9cd633b21364e6d1dda85b5698b73d627ad546cebd8d883b127725306eeadc⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h22 : GammaIrreducible2Modes.m366.check models[2]! input22=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input23 : Chunk := ⟨57,
      wordBlock 15 35 0x16c46e0a5c84ba23866f1016380d107a36346eea9cd909b27368eb16e664cd005a14b8027642f589eb551b3a4095006bc8d7b1b107624ee4a60ddc409a00b40d6adc⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h23 : GammaIrreducible2Modes.m366.check models[2]! input23=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input24 : Chunk := ⟨58,
      wordBlock 15 36 0xa887690ed625b11b9a9817710e62c4c809990b46068c5d1b1a3774ad6a5ad4b7b5698b733266802d0a5c013b217ac4f5aa8d9d204a8035ec706ee204c88ba00b40d6adc⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h24 : GammaIrreducible2Modes.m366.check models[2]! input24=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input25 : Chunk := ⟨59,
      wordBlock 15 37 0x5b11b8297212e49dd11c0bb866f1016380c8bba20f44de95ad439a96b52dea9cd909b2736ad316e664cd005c013b217ad546ce9025401af235ec6c41d893b9298813401681a⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h25 : GammaIrreducible2Modes.m366.check models[2]! input25=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input26 : Chunk := ⟨60,
      wordBlock 15 46 0x2b4b56b6b0a7694ed625af4b8297212e49e19bc40588731626380ca81990b441e8c0d18ba36346ee942d2b5a96f54e6c84d939b50b6ad316e6802e009eb13d6aa4095006bc8d883b127725306ee204c88ba00b40d6adc⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h26 : GammaIrreducible2Modes.m366.check models[2]! input26=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input27 : Chunk := ⟨61,
      wordBlock 15 38 0x29d9d443b4876b12d6a5af4b6237052e88e19bc4398b132026642d181a31746c68ddd4b5a96f58ced1d664cd005c013b21a3674812a00d7b1b127725306ee204c88ba00b40d6adc⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h27 : GammaIrreducible2Modes.m366.check models[2]! input27=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input28 : Chunk := ⟨62,
      wordBlock 15 51 0xec99e96d214a5695502b08d696ad695adab88d812b1a1694ed625ad4b5e96c46e0a5c84b927744706e615ac5098b13262e540d107a26f46068c5d1b1a3774a1695ad539b21364e6d42dab4c5b999334297642f589eb55883b127725306eeadc⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h28 : GammaIrreducible2Modes.m366.check models[2]! input28=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input29 : Chunk := ⟨70,
      wordBlock 15 45 0x36ae6f53510ea80d696b0876342cc1da43b5896b52d7a5b01b9278b13182e380ca0b9523321664dcf13a10b46068c5d285a92b525eac4da0bb50b6a5316e660ccc99d90bd627ad546cebd8d893b9299117226e64a⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h29 : GammaIrreducible2Modes.m366.check models[2]! input29=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

theorem span364 : GammaIrreducible2Modes.m364.Ranked models[2]! GammaPrefixes.p31 10 12 :=
  ((ModeRow.Ranked.leaf (j:=10) (ids:=GammaPrefixes.p31) input0 (by decide +kernel) h0).append (ModeRow.Ranked.leaf (j:=11) (ids:=GammaPrefixes.p31) input1 (by decide +kernel) h1))

theorem span366 : GammaIrreducible2Modes.m366.Ranked models[2]! GammaPrefixes.p32 0 28 :=
  (((((ModeRow.Ranked.leaf (j:=0) (ids:=GammaPrefixes.p32) input2 (by decide +kernel) h2).append ((ModeRow.Ranked.leaf (j:=1) (ids:=GammaPrefixes.p32) input3 (by decide +kernel) h3).append (ModeRow.Ranked.leaf (j:=2) (ids:=GammaPrefixes.p32) input4 (by decide +kernel) h4))).append (((ModeRow.Ranked.leaf (j:=3) (ids:=GammaPrefixes.p32) input5 (by decide +kernel) h5).append (ModeRow.Ranked.leaf (j:=4) (ids:=GammaPrefixes.p32) input6 (by decide +kernel) h6)).append ((ModeRow.Ranked.leaf (j:=5) (ids:=GammaPrefixes.p32) input7 (by decide +kernel) h7).append (ModeRow.Ranked.leaf (j:=6) (ids:=GammaPrefixes.p32) input8 (by decide +kernel) h8)))).append (((ModeRow.Ranked.leaf (j:=7) (ids:=GammaPrefixes.p32) input9 (by decide +kernel) h9).append ((ModeRow.Ranked.leaf (j:=8) (ids:=GammaPrefixes.p32) input10 (by decide +kernel) h10).append (ModeRow.Ranked.leaf (j:=9) (ids:=GammaPrefixes.p32) input11 (by decide +kernel) h11))).append (((ModeRow.Ranked.leaf (j:=10) (ids:=GammaPrefixes.p32) input12 (by decide +kernel) h12).append (ModeRow.Ranked.leaf (j:=11) (ids:=GammaPrefixes.p32) input13 (by decide +kernel) h13)).append ((ModeRow.Ranked.leaf (j:=12) (ids:=GammaPrefixes.p32) input14 (by decide +kernel) h14).append (ModeRow.Ranked.leaf (j:=13) (ids:=GammaPrefixes.p32) input15 (by decide +kernel) h15))))).append ((((ModeRow.Ranked.leaf (j:=14) (ids:=GammaPrefixes.p32) input16 (by decide +kernel) h16).append ((ModeRow.Ranked.leaf (j:=15) (ids:=GammaPrefixes.p32) input17 (by decide +kernel) h17).append (ModeRow.Ranked.leaf (j:=16) (ids:=GammaPrefixes.p32) input18 (by decide +kernel) h18))).append (((ModeRow.Ranked.leaf (j:=17) (ids:=GammaPrefixes.p32) input19 (by decide +kernel) h19).append (ModeRow.Ranked.leaf (j:=18) (ids:=GammaPrefixes.p32) input20 (by decide +kernel) h20)).append ((ModeRow.Ranked.leaf (j:=19) (ids:=GammaPrefixes.p32) input21 (by decide +kernel) h21).append (ModeRow.Ranked.leaf (j:=20) (ids:=GammaPrefixes.p32) input22 (by decide +kernel) h22)))).append (((ModeRow.Ranked.leaf (j:=21) (ids:=GammaPrefixes.p32) input23 (by decide +kernel) h23).append ((ModeRow.Ranked.leaf (j:=22) (ids:=GammaPrefixes.p32) input24 (by decide +kernel) h24).append (ModeRow.Ranked.leaf (j:=23) (ids:=GammaPrefixes.p32) input25 (by decide +kernel) h25))).append (((ModeRow.Ranked.leaf (j:=24) (ids:=GammaPrefixes.p32) input26 (by decide +kernel) h26).append (ModeRow.Ranked.leaf (j:=25) (ids:=GammaPrefixes.p32) input27 (by decide +kernel) h27)).append ((ModeRow.Ranked.leaf (j:=26) (ids:=GammaPrefixes.p32) input28 (by decide +kernel) h28).append (ModeRow.Ranked.leaf (j:=27) (ids:=GammaPrefixes.p32) input29 (by decide +kernel) h29))))))


end Seven.GateBits.GammaIrreducible2Rows2
