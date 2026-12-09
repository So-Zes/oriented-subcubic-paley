module

public import Draft.Core.GateComputedColumn
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.GammaIrreducible7Modes
public import Draft.Core.GateRowsData.GammaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.GammaIrreducible7Rows4

def input0 : Chunk := ⟨3,
      wordBlock 15 60 0x902722ce599cd2d9aa449589371d9c44b0926524ea4a1494a92d6005c268921724ce5b9cd8a20bc41b884f112e30a06160ca8199835386e70e0a205d413a82d509aa37050b0a661510aa995542ae66035c0b3825704ce1b845888ee5282e5c5cc6a28d05959358aca582e711a23c54b0b ++
      wordBlock 15 26 0x8532b8c2d4cb4360a992a62e5c5d48e2925885448aa916124609265c4e10b371d5244488e6122eac9d866d0e022a04789⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : GammaIrreducible7Modes.m1162.check models[2]! input0=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input1 : Chunk := ⟨7,
      wordBlock 15 60 0x881311b6358c7899015202e4094813913722ce46148ea9613342a6a9101624a849709361d9c404a9265250a4b156e3002e375490a925524c889716162eac6a70dce1c1438a871b0e76205d4e629dc5510aa995542ae65612ace58167182a38547328ee5282e5c5cc6a99d46971358cd2a ++
      wordBlock 15 60 0x571918463a897362eec6548ccd9c1238a471a8e7524ed5448aa715ce2c5d58dab3b6304c7318ee3216a4cdcab3973643b48ab1214242c4898997133627084e70b2918123026626ce521d2a3aa48395076a19b44489035210a42548ba91b52a0a57154b8ab91584aca482ed062e0cdc336 ++
      wordBlock 15 3 0x7088e712a0c⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : GammaIrreducible7Modes.m1162.check models[2]! input1=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input2 : Chunk := ⟨8,
      wordBlock 15 60 0x866d0e022a045709167230a599925624dc809512c249d494a92d613446ea921724ce5b9cd8a20bc41b884f112e30a06160ca8199838287150e361cec40ba827505aa13546e0a1614cc2c2559cb01ae059c12b82670dc22c4460a8ee52e2e6354cea28d05958d2e2ca582e711a23c54b0b ++
      wordBlock 15 27 0x738a029c15394a72d4cb09172e2ea47048e291cea5449214e4a9932e2cdc6b90ea92398481a90952a025704d6ca96d52e2ae4⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : GammaIrreducible7Modes.m1162.check models[2]! input2=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input3 : Chunk := ⟨10,
      wordBlock 15 60 0x961334b492a125c24d85bb8c941b54404a926125024b04dc2a4c16cec4b08dd524224944930213c53a0a94175632a06660d4e1c1438a871b0e76205d426a8a8115822e046e09cc54cc2b99584ab396158437089d1142229445888c1531aa67510ee31306970eaa219d4660a261570c330 ++
      wordBlock 15 40 0x80ba43990c692e62c247048e291cea544904d64a84988971331488ab132827005948c0918c031d0903522eaa5c55c8acc5652417687011036329466a8f13202a40948b09181230a47448ea⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : GammaIrreducible7Modes.m1162.check models[2]! input3=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input4 : Chunk := ⟨14,
      wordBlock 15 60 0xc31ba96f696ed42da89b551b6336e66dd2dbb9ec156c1b6896d4edaa5b74d689b6176c6ed9adb3aca9996332e6668cd305a74b5296b02e509cc13c6aa5694b129a25374a9835606b98d853b287654ecc1e2c4c6899317286e585cb1ba16b4a16982d335aa718773ae1a2e775530cee78a ++
      wordBlock 15 10 0x187331766d6cde068a9d19bad6d696ed6260ed⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : GammaIrreducible7Modes.m1162.check models[2]! input4=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input5 : Chunk := ⟨15,
      wordBlock 15 60 0xda5bb50b6a930266d82db85c953b41a02752c6b60db41b6e376134856d85db1bb6736ceb12e668cd305a74b5296b02e509d10baa1784542ce95a54c1ab035846b98d751aee3660ee0a64c5ca1b96172c6e60ace15a50b5066a9cd719ae71913354175c2f4aa9c25541ad63604f0cee384 ++
      wordBlock 15 27 0x1585abab5a14b5396e32dce31766d42dac5bc0bac17612f54a8bb519ba4294cdac4dd8b3b5836c26e52618dc449a02b4606d0d⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : GammaIrreducible7Modes.m1162.check models[2]! input5=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input6 : Chunk := ⟨17,
      wordBlock 15 60 0xca81994b3c16b0bda1bb4b76a16d5264dcd285ec15013a96364ceda1db53bb0992776c16d84db15b6336cd6d9c60dcc4b995335817284e609d10baa178d542ce899d2b4ab035846c29d943b2a7660ee0a605dc13b943742d6942d305a66b5066a9cd719ae728b9d384ad63604f1c2678a ++
      wordBlock 15 27 0x199ab005b1366c42ee07036e12dce85a82f5c5b3366842d959b3736a66d6cde05e52bd52a3374852d29da5bb6176ccee52646d⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : GammaIrreducible7Modes.m1162.check models[2]! input6=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input7 : Chunk := ⟨21,
      wordBlock 15 60 0x7683404e92a54b1b6836d46db8dd84c01b8973361690adb09b6336ce312e668cd4a5ac0b9427442ea85e113c6a79c4f3aa859d2b4a5895606b08d731aea35dc6cc1dc14b8a9817716264c5cc159c2b42d6942d419aa735c66b9c644cd505c613d2aa7095506b58d813c70990374616a5c ++
      wordBlock 15 26 0x1e72d756b429ae2f606b176666cda85b58b781a337626ed2a5a5cb5896b93076e46dda15b4ab6a16d52604cd285b61392a⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : GammaIrreducible7Modes.m1162.check models[2]! input7=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input8 : Chunk := ⟨22,
      wordBlock 15 60 0xd589ab93585eca5da1bb4b76a16d5264dcdb09b7136ea7b054952c99db43b6a76dcf006e25cc93b9b0b6c16d8adb34c1b989732a67284e609e113c6a79c4f3aa859d133a589614eca1d953b3077052e2a605dc13b8b13262e50dcc15a16b4a16982d335a831c615173c81b9e2b4616a5c ++
      wordBlock 15 39 0xd4d5a12d78a604ac2d989b34c56e6ce1a9e12bce5aee5614999b36566cd4da99b5b378a7024eb91e52bd52a33748529125540aca56952d2e5ac4b5c96c2ed99dd52c1db8893236e782⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h8 : GammaIrreducible7Modes.m1162.check models[2]! input8=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input9 : Chunk := ⟨24,
      wordBlock 15 60 0xda1bb4b76a26d546d8cdb99b7536eea4a95b06da25b54b6e9803712e66c2d689b6176c6ed9d654ccb1997333466982d3a5a94b5817844f1a9e713ceaa5694b129a25374a9835606b98dc14b8a981771626344c98b94372c2e58dcc15a16b5066a9c61dce309d70dd54c33b90374616a5c ++
      wordBlock 15 27 0x1427a8ab525cad8d6a72e6230e662ecdad9bc0bb09a4295adac605a54b4b96b12d70dae4b6136cc6ea2618dcca59e2740568c0⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h9 : GammaIrreducible7Modes.m1162.check models[2]! input9=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

theorem span1162 : GammaIrreducible7Modes.m1162.Ranked models[2]! GammaPrefixes.p31 2 12 :=
  ((((ModeRow.Ranked.leaf (j:=2) (ids:=GammaPrefixes.p31) input0 (by decide +kernel) h0).append (ModeRow.Ranked.leaf (j:=3) (ids:=GammaPrefixes.p31) input1 (by decide +kernel) h1)).append ((ModeRow.Ranked.leaf (j:=4) (ids:=GammaPrefixes.p31) input2 (by decide +kernel) h2).append ((ModeRow.Ranked.leaf (j:=5) (ids:=GammaPrefixes.p31) input3 (by decide +kernel) h3).append (ModeRow.Ranked.leaf (j:=6) (ids:=GammaPrefixes.p31) input4 (by decide +kernel) h4)))).append (((ModeRow.Ranked.leaf (j:=7) (ids:=GammaPrefixes.p31) input5 (by decide +kernel) h5).append (ModeRow.Ranked.leaf (j:=8) (ids:=GammaPrefixes.p31) input6 (by decide +kernel) h6)).append ((ModeRow.Ranked.leaf (j:=9) (ids:=GammaPrefixes.p31) input7 (by decide +kernel) h7).append ((ModeRow.Ranked.leaf (j:=10) (ids:=GammaPrefixes.p31) input8 (by decide +kernel) h8).append (ModeRow.Ranked.leaf (j:=11) (ids:=GammaPrefixes.p31) input9 (by decide +kernel) h9)))))


end Seven.GateBits.GammaIrreducible7Rows4
