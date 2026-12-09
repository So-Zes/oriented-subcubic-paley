module

public import Draft.Core.GateComputedColumn
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.TetraIrreducible1Modes
public import Draft.Core.GateRowsData.TetraPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.TetraIrreducible1Rows2

def input0 : Chunk := ⟨90,
      wordBlock 12 41 0x3305ad65279583288a88b89b8cb990992ae3ba4c2dc64c8ac8cca4ca5cd2cd5d1cd2d1ad2303a03a442842d67268a79281b8d2a64acbb1ccaccadd14d15⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : TetraIrreducible1Modes.m368.check models[0]! input0=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input1 : Chunk := ⟨91,
      wordBlock 12 43 0x14e33636646d56574e81281e83289b8ca8cba5cae3ae4b0bb14c2dc64c8aca5cd4cd5d1cd2cd550f615e23642d67668a81b8d2a63a64acbaccb1bb1ccadd14d65⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : TetraIrreducible1Modes.m368.check models[0]! input1=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input2 : Chunk := ⟨92,
      wordBlock 12 39 0x6326668128288a88caa5cad4b14c2dc64c65c8aca8cd2d1cd2cd4cd5c0f623023642842d54867668a68e8d08d2a63a64acbaccb1bb1cd14d64d65⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : TetraIrreducible1Modes.m368.check models[0]! input2=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input3 : Chunk := ⟨93,
      wordBlock 12 49 0x21c33046d47056566668874e81081e82883088889b8a88c88cb8f095ba1ca5ca8bb0bc2cc2dc64c65ca8d10d4cd54d55d5c15b15e23023642842d54867681b8d0a63a64acbb1bd64d65⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : TetraIrreducible1Modes.m368.check models[0]! input3=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input4 : Chunk := ⟨94,
      wordBlock 12 44 0x14e2f631c46d56574e81081283088888a8a88ca8f2a5cac8ae4b14c2dc65c8aca8cd2cd4d1cd2c0f615e23023642842d67267668a68e8d08d2a64accb1cd12d14d65⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : TetraIrreducible1Modes.m368.check models[0]! input4=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input5 : Chunk := ⟨95,
      wordBlock 12 47 0xaf214b22833036056067081281e82883083288a89b8a88ca8f08f295ba5bacaae3b0bc2dc8aca5cd2cd5d10d60d630f615b23023642842d54868a68e81b8d08d2a63acbb1bcad⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : TetraIrreducible1Modes.m368.check models[0]! input5=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input6 : Chunk := ⟨96,
      wordBlock 12 45 0x36056065666668882883088889b8a88ca8f295ba1ba5cad4ae4b0bb0cb14c64ca8cd4d1cd2cd60d630f615b23042854867267681b8d08d2a63a64acbaccb1bb1cd12d14⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : TetraIrreducible1Modes.m368.check models[0]! input6=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input7 : Chunk := ⟨97,
      wordBlock 12 47 0xf231c46846d47056563265281081282883083288a89b8ca8f2a5ca60ad4ae3ae4b14c65c8aca5cd5d2cd4cd5c23042842d54867268a81b8d2a64acbaccb1ccadd12d14d64d65⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : TetraIrreducible1Modes.m368.check models[0]! input7=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input8 : Chunk := ⟨147,
      wordBlock 12 54 0x2f43143343364694714755a96aa6b671674a78e7a988a89a8aa8d695aa59a5ca71a74a89af4b14ba1c64c8dca2cd4d1ad1cd2ad2cd4dd55d5a0f654d67167668a68e791796a61a64accb1ccaad14d15d62⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h8 : TetraIrreducible1Modes.m368.check models[0]! input8=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input9 : Chunk := ⟨148,
      wordBlock 12 50 0x8f631c3343363643903963a24706566b67167a27aa88888a89a8aa8d6992a5cae4af4b14c62c8dca2ca4d1cd2cd4dd55d5c0f654854d67267668a68e792796a64accb1ccaacacd14d15d64⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h9 : TetraIrreducible1Modes.m368.check models[0]! input9=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input10 : Chunk := ⟨149,
      wordBlock 12 54 0x57015c1751a931c3303343643964614694714754c95a96616b67117a17a98888c88f0a59a71a8caf1b0cb14ba1c8dca4d1cd2cd4dd55d5c54854d67167668968e7917968d0a61ac9b19b1ccacd14d15d64⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h10 : TetraIrreducible1Modes.m368.check models[0]! input10=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input11 : Chunk := ⟨150,
      wordBlock 12 41 0x4756627a27aa8aa8ca8f295a992af4b14ba1ba4ca4d2cd4ad4cd54d5ad5c3a454967267668a68e7927968d2a61a64ac9accb19b1ccaacacd12d14d62d64⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h11 : TetraIrreducible1Modes.m368.check models[0]! input11=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input12 : Chunk := ⟨151,
      wordBlock 12 56 0xf11961aa2f03303903963a24614694704714c96616626b67117127a27aa88a89a8aa8c88f095a990992a59a71ae1af1b11c8dca2d1ad2ad4ad4dd55d5a54d67267668a68e7927968d0a61ac9b19caad12d15d62⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h12 : TetraIrreducible1Modes.m368.check models[0]! input12=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input13 : Chunk := ⟨152,
      wordBlock 12 36 0x4717aa8aa8f295a992b14ba1ba4d2cd4cd5ad5c0f63a454967267668968a7917928d08d2a61a64ac9accb19b1ccaacacd12d14d62d64⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h13 : TetraIrreducible1Modes.m368.check models[0]! input13=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input14 : Chunk := ⟨153,
      wordBlock 12 42 0x4716627a27aa8aa8ca8f295a992af4b14ba1ba4ca4d2cd4cd4dd54d5ad5c3a454954d67167268968a7917928d2a61a64ac9accb19b1ccaacacd14d15d62d64⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h14 : TetraIrreducible1Modes.m368.check models[0]! input14=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input15 : Chunk := ⟨154,
      wordBlock 12 45 0x3ac40d4355595615a963268d7127a97aa8328aa8ca8d18f295a992af1af4b1aba1ba4c2ac8dd2ad4dd5c0f50f63a454954d68a79279681a8d2ac9acccaad12d15d62d64⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h15 : TetraIrreducible1Modes.m368.check models[0]! input15=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input16 : Chunk := ⟨155,
      wordBlock 12 38 0x33074e7948308328aa8f2af4b14ba4c2ac8dca2ca4cd2d2cd4dd55d5c0f62302363a454854d68a68e79681a8d08d2accb1ccaacacd14d15d64⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h16 : TetraIrreducible1Modes.m368.check models[0]! input16=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input17 : Chunk := ⟨156,
      wordBlock 12 44 0x4195615a96316b17a17a98108198308c88d5a19a89a8caceaf1b0cb14ba1c8dca4cd5d1cd2cd4dd55d5c0f50f623042954954d6897917968d0ac9b1ccacd14d15d64⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h17 : TetraIrreducible1Modes.m368.check models[0]! input17=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input18 : Chunk := ⟨157,
      wordBlock 12 36 0x7a17a983083295aaceaf1b0cb14ba1c2ad2cd5ad5c0f50f623023654954d68a68e79179681a8d08d2ac9b19b1ccaacacd12d14d62d64⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h18 : TetraIrreducible1Modes.m368.check models[0]! input18=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input19 : Chunk := ⟨158,
      wordBlock 12 47 0xaa11aa6aa7127957a27aa81081983083289a8aa8c88f295a992a19acead1ae1af1b1ac8dca2cd5d2ad4dd55d5a0f50f623023642954d68a68e79281a8d08d2ac9caad12d15d62⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h19 : TetraIrreducible1Modes.m368.check models[0]! input19=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input20 : Chunk := ⟨159,
      wordBlock 12 46 0x33454c5616aa71174a74e7948108198308aaa19ad4ae4af4b11b14ba4ca4d1ad1cd2cd4cd54d5ad5c0f62303a442954968968a7968d0ac9accb19b1ccaacacd12d14d62d64⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h20 : TetraIrreducible1Modes.m368.check models[0]! input20=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input21 : Chunk := ⟨160,
      wordBlock 12 59 0xaf215915c23231c3343643a24354cd5595616326a96aa6b16b27117127957a27aa82a8328888f295a992a8cacab0cb11b14c2aca4d2ad2cd4cd4dd54d55d5ad5c0f554954d68968a79281a8d2b19b1ccaacacd14d15d62d64⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h21 : TetraIrreducible1Modes.m368.check models[0]! input21=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input22 : Chunk := ⟨161,
      wordBlock 12 44 0x1aa3963ac42c5615a96567167a27a97aa8d18f295a992a5caf1b14ba1ba4c64d1cd2cd4dd5ad5c0f50f62342363a454954d6767927968d2a64ac9accb1cd14d62d64⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h22 : TetraIrreducible1Modes.m368.check models[0]! input22=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input23 : Chunk := ⟨162,
      wordBlock 12 55 0xb1015c1aa1ac2f63363643a23ac40843043554e65667471678e7a27aa81082a8308328d6990992a5caf4b0cb14ba4c2ac2cc64d1ad1cd2ad2cd4cd54d5c0f62342363a467679279681aa64accb1cd14d15d64⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h23 : TetraIrreducible1Modes.m368.check models[0]! input23=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input24 : Chunk := ⟨163,
      wordBlock 12 44 0x31c3944614714cd5a96616707a17a98108d5990a1ca59aceb0cb14ba1ba4c2ccd5d1cd2cd4dd55d610f50f62302343a454954d6717917968d0a61ac9b19b1cd14d15⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h24 : TetraIrreducible1Modes.m368.check models[0]! input24=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input25 : Chunk := ⟨164,
      wordBlock 12 42 0x46c7a17a27aa81082a8328d18f2990a59b14ba1c64cd4cd5d1ad1cd2cd4dd55d610f50f623023654954d67167279279681a8d2a61a64ac9accb19b1cd12d14⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h25 : TetraIrreducible1Modes.m368.check models[0]! input25=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input26 : Chunk := ⟨165,
      wordBlock 12 47 0x2f03a24304614694714cd66167071678e7a27aa81082a8328ca8f295a990a59af1b11c2acd5d10d1ad2ad4ad4dd55d5a0f523023654d67179279681a8d08d2a61ac9b19d12d62⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h26 : TetraIrreducible1Modes.m368.check models[0]! input26=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input27 : Chunk := ⟨166,
      wordBlock 12 48 0x7ac0f24694714c954e63666174e78e7948ca8f2a1ca59a5caf4b11b14ba4c2cc62c64cd2d1ad1cd2ad2cd4cd5c0f62342363a46726767968d08d2a61a64ac9accb19b1cd12d14d64⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h27 : TetraIrreducible1Modes.m368.check models[0]! input27=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input28 : Chunk := ⟨167,
      wordBlock 12 46 0x4716617957aa8108d18f295a990992a1ca59a5cb11b14ba4c2cc62c64cd5d1ad1cd2ad2cd4ad4dd55d5a0f52302343a454d6716727928d2a61a64ac9accb19b1cd14d15d62⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h28 : TetraIrreducible1Modes.m368.check models[0]! input28=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input29 : Chunk := ⟨168,
      wordBlock 12 44 0x15933433640d47155966174e81988a89a8aa95aa19a1ca59a71b14ba4c2cc8dca2d1cd2cd4dd52d55d5a2342363a442954954d67167668a796a61b1ccaad14d15d62⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h29 : TetraIrreducible1Modes.m368.check models[0]! input29=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

theorem span368 : TetraIrreducible1Modes.m368.Ranked models[0]! TetraPrefixes.p22 58 88 :=
  (((((ModeRow.Ranked.leaf (j:=58) (ids:=TetraPrefixes.p22) input0 (by decide +kernel) h0).append ((ModeRow.Ranked.leaf (j:=59) (ids:=TetraPrefixes.p22) input1 (by decide +kernel) h1).append (ModeRow.Ranked.leaf (j:=60) (ids:=TetraPrefixes.p22) input2 (by decide +kernel) h2))).append (((ModeRow.Ranked.leaf (j:=61) (ids:=TetraPrefixes.p22) input3 (by decide +kernel) h3).append (ModeRow.Ranked.leaf (j:=62) (ids:=TetraPrefixes.p22) input4 (by decide +kernel) h4)).append ((ModeRow.Ranked.leaf (j:=63) (ids:=TetraPrefixes.p22) input5 (by decide +kernel) h5).append (ModeRow.Ranked.leaf (j:=64) (ids:=TetraPrefixes.p22) input6 (by decide +kernel) h6)))).append ((((ModeRow.Ranked.leaf (j:=65) (ids:=TetraPrefixes.p22) input7 (by decide +kernel) h7).append (ModeRow.Ranked.leaf (j:=66) (ids:=TetraPrefixes.p22) input8 (by decide +kernel) h8)).append ((ModeRow.Ranked.leaf (j:=67) (ids:=TetraPrefixes.p22) input9 (by decide +kernel) h9).append (ModeRow.Ranked.leaf (j:=68) (ids:=TetraPrefixes.p22) input10 (by decide +kernel) h10))).append (((ModeRow.Ranked.leaf (j:=69) (ids:=TetraPrefixes.p22) input11 (by decide +kernel) h11).append (ModeRow.Ranked.leaf (j:=70) (ids:=TetraPrefixes.p22) input12 (by decide +kernel) h12)).append ((ModeRow.Ranked.leaf (j:=71) (ids:=TetraPrefixes.p22) input13 (by decide +kernel) h13).append (ModeRow.Ranked.leaf (j:=72) (ids:=TetraPrefixes.p22) input14 (by decide +kernel) h14))))).append ((((ModeRow.Ranked.leaf (j:=73) (ids:=TetraPrefixes.p22) input15 (by decide +kernel) h15).append ((ModeRow.Ranked.leaf (j:=74) (ids:=TetraPrefixes.p22) input16 (by decide +kernel) h16).append (ModeRow.Ranked.leaf (j:=75) (ids:=TetraPrefixes.p22) input17 (by decide +kernel) h17))).append (((ModeRow.Ranked.leaf (j:=76) (ids:=TetraPrefixes.p22) input18 (by decide +kernel) h18).append (ModeRow.Ranked.leaf (j:=77) (ids:=TetraPrefixes.p22) input19 (by decide +kernel) h19)).append ((ModeRow.Ranked.leaf (j:=78) (ids:=TetraPrefixes.p22) input20 (by decide +kernel) h20).append (ModeRow.Ranked.leaf (j:=79) (ids:=TetraPrefixes.p22) input21 (by decide +kernel) h21)))).append ((((ModeRow.Ranked.leaf (j:=80) (ids:=TetraPrefixes.p22) input22 (by decide +kernel) h22).append (ModeRow.Ranked.leaf (j:=81) (ids:=TetraPrefixes.p22) input23 (by decide +kernel) h23)).append ((ModeRow.Ranked.leaf (j:=82) (ids:=TetraPrefixes.p22) input24 (by decide +kernel) h24).append (ModeRow.Ranked.leaf (j:=83) (ids:=TetraPrefixes.p22) input25 (by decide +kernel) h25))).append (((ModeRow.Ranked.leaf (j:=84) (ids:=TetraPrefixes.p22) input26 (by decide +kernel) h26).append (ModeRow.Ranked.leaf (j:=85) (ids:=TetraPrefixes.p22) input27 (by decide +kernel) h27)).append ((ModeRow.Ranked.leaf (j:=86) (ids:=TetraPrefixes.p22) input28 (by decide +kernel) h28).append (ModeRow.Ranked.leaf (j:=87) (ids:=TetraPrefixes.p22) input29 (by decide +kernel) h29))))))


end Seven.GateBits.TetraIrreducible1Rows2
