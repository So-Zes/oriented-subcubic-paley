module

public import Draft.Core.GateComputedColumn
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.TetraIrreducible1Modes
public import Draft.Core.GateRowsData.TetraPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.TetraIrreducible1Rows3

def input0 : Chunk := ⟨169,
      wordBlock 12 57 0x15c3363643a247067067467568868c68d7167a27aa81081282a830832888990992a1ca5ca74a8cb0cb14ba4c2ac2cc8cc8dca4d1ad1cd2ad2cd4cd4dd54d55d5c2342363a454854d79279681aa64b1ccacd14d15d64⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : TetraIrreducible1Modes.m368.check models[0]! input0=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input1 : Chunk := ⟨170,
      wordBlock 12 54 0x15c33040946947155956165666168868d74e790794795819830888990a19a1ca59a5ca71a74a8cb0cb14ba4c2cc8dca4d1cd2cd4cd4dd54d55d5c2342363a442954954d671676a61a64b1ccacd14d15d64⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : TetraIrreducible1Modes.m368.check models[0]! input1=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input2 : Chunk := ⟨171,
      wordBlock 12 48 0x3343a24694714756617a281983083289a8aa95aa71a8cb0cb11b14c2aca2ca4d2cd4dd54d55d5ad5c23023642954954d67167668968a79279681aa61b19b1ccaacacd12d14d62d64⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : TetraIrreducible1Modes.m368.check models[0]! input2=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input3 : Chunk := ⟨172,
      wordBlock 12 60 0x1963303363963a240946146947047155956166167068d6aa71674978e7a27aa81281982a83083288a89a8aa95a990992a19a59a71b1ac2ac8dca2d2ad4ad4dd52d55d5a23023642954954d67168a79279681aa61caad12d15d62 ++
      wordBlock 12 1 0x159⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : TetraIrreducible1Modes.m368.check models[0]! input3=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input4 : Chunk := ⟨173,
      wordBlock 12 44 0x47166167074a81988a89a8aa95aa1ca71a8cb11b14ba4c2cca2ca4d2cd4ad4cd52d54d5ad5c2342363a442954854967168968a796a61b19b1ccaacacd12d14d62d64⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : TetraIrreducible1Modes.m368.check models[0]! input4=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input5 : Chunk := ⟨174,
      wordBlock 12 58 0x33042c4704756706746756a96aa71174a79479581083088888a89a8aa95a990a1ca5ca74a8cb11b14ba4c2cc64c8dca2ca4d1cd2ad2cd4cd4dd54d55d5ad5c2302343a454954d68968aa64b19b1ccaacacd14d15d62d64⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : TetraIrreducible1Modes.m368.check models[0]! input5=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input6 : Chunk := ⟨175,
      wordBlock 12 46 0x1ac3a24194755596b67a17aa8198ca8f295a992a19a59a71a89ad4af4ba1ba4c8dca9d4dd55d5ad5c0f50f62363a442954954d67167668968e7927968d2a61ac9accd62d64⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : TetraIrreducible1Modes.m368.check models[0]! input6=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input7 : Chunk := ⟨176,
      wordBlock 12 48 0x1761aa3a23ac40d4354704756567aa81083088888a89a8aa8d6992a1ca5ca74ad4af4ba4c2cc62c64c8aca2d4dd55d5c0f62302343a454854d67267668a68e792796a64acccaad64⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : TetraIrreducible1Modes.m368.check models[0]! input7=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input8 : Chunk := ⟨177,
      wordBlock 12 49 0x2f64194754cd5595a96566b67a17a98108198d18d58d6a1ca59a5ca74a89acead1af1ba1c2cc64c8dca9cd5d4dd55d5c0f50f623423642954954d67167668968e791796a61a64ac9d64⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h8 : TetraIrreducible1Modes.m368.check models[0]! input8=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input9 : Chunk := ⟨178,
      wordBlock 12 50 0x4194cd5595a96617a17a97aa81989a8aa8d58d6992a19a59a5ca74a8cacead1af1ba1ba4c62c8cc8dca4cd5d4dd55d610f50f62363a442954954d67267668a68e792796a61a64ac9caacac⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h9 : TetraIrreducible1Modes.m368.check models[0]! input9=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input10 : Chunk := ⟨179,
      wordBlock 12 51 0xba2ccd3a24194614694cd5616566627a27aa81081983088888a89a8aa8ca8f295a992a19a59a71acac62c8aca2cd5d4ad4dd52d55d5a0f523042954954d67267668a68e7927968d2a61caad62⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h10 : TetraIrreducible1Modes.m368.check models[0]! input10=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input11 : Chunk := ⟨180,
      wordBlock 12 48 0xd61ac4195615a97aa81081989a8aa8d6992a19a59a5ca71a74a89a8cad4af4ba1ba4c62c8aca2ca4d4cd54d5c0f62303a442954854967167268968a792796a61a64acccaacacd64⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h11 : TetraIrreducible1Modes.m368.check models[0]! input11=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input12 : Chunk := ⟨181,
      wordBlock 12 45 0x1aa4757a981089a8aa8ca95a992a1ca5ca74a8cacaba1ba4c2cc62c8aca4d4cd4dd54d55d5ad5c0f52302343a454854d67167268968a7917928d2a61a64caacacd62d64⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h12 : TetraIrreducible1Modes.m368.check models[0]! input12=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input13 : Chunk := ⟨182,
      wordBlock 12 46 0x1a931c42c4694714754cd5a96367a17a982a83289a8aa8ca8f2a59a89acab14ba4c2ac2cc8dca2cd2cd5d1cd2c0f52342363a467167668a68e79179681a8d2a61b1ccaad14⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h13 : TetraIrreducible1Modes.m368.check models[0]! input13=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input14 : Chunk := ⟨183,
      wordBlock 12 49 0x3a242c4707167a281082a83083288889a8aa8ca8f08f2990a1ca62ac8acaaceb14ba4c2ac2cc8aca2cd2d1ad1cd2ad2c0f62342363a467267668a68e79279681a8d08d2b1ccaad14d15⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h14 : TetraIrreducible1Modes.m368.check models[0]! input14=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input15 : Chunk := ⟨184,
      wordBlock 12 47 0x88dcd02f031c3343944194754c95a96617a17a98108198308888c8990a1ca59a89af1b14ba1ba4c2cc8dca9d1cd2c2302343a442967167668968e7917968d0a61ac9b1cd14d15⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h15 : TetraIrreducible1Modes.m368.check models[0]! input15=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input16 : Chunk := ⟨185,
      wordBlock 12 48 0x4755a97a981082a83083288889a8aa8ca990a59a5ca74ac8acaaceb1aba1ba4c2ac62c8dca2ca4cd2d10d1ad2a0f62302363a467267668a68e79279681a8d08d2a61a64caacacd12⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h16 : TetraIrreducible1Modes.m368.check models[0]! input16=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input17 : Chunk := ⟨186,
      wordBlock 12 51 0x3363964707167a27aa81982a83083288889a8aa8c88ca8f2990992a19a62acead1ae1af1b1ac62c8ac8dca2cd2cd5d10d1ad2a0f50f623023642967267668a68e79279681a8d08d2ac9caad12⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h17 : TetraIrreducible1Modes.m368.check models[0]! input17=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input18 : Chunk := ⟨187,
      wordBlock 12 50 0x39441942c4304c95a97a27aa81983088889a8aa8c8992a59a5ca71a74a89af1b14ba1ba4c2cc62c8ac8cca2ca4d1cd2c2342363a442967167268968a7927968d0a61a64ac9b1ccaacacd14⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h18 : TetraIrreducible1Modes.m368.check models[0]! input18=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input19 : Chunk := ⟨188,
      wordBlock 12 43 0x31c4354695a981082a83083289a8aa8ca990a59a5cacaba4c2ac2cc8dca4cd2cd5d1cd2c0f52302343a467167268968a79179281a8d2a61a64b1ccaacacd14d15⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h19 : TetraIrreducible1Modes.m368.check models[0]! input19=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input20 : Chunk := ⟨189,
      wordBlock 12 45 0x3143364694cd56163674e81281983289a8aa8ca8f2a19a59a5ca71b14c64c8dcd4cd5d1cd2cd4dd55d610f50f623642954954d67167668a81a8d2a61a64accb1ccaad14⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h20 : TetraIrreducible1Modes.m368.check models[0]! input20=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input21 : Chunk := ⟨190,
      wordBlock 12 43 0x31c33636465671681081283083289a8aa8f2a1cac8af4b14c2ac64c8aca2cd2d1cd2cd4dd55d5c0f623423654854d67668a68e81a8d08d2a64accb1ccaad14d64⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h21 : TetraIrreducible1Modes.m368.check models[0]! input21=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input22 : Chunk := ⟨191,
      wordBlock 12 57 0x11946cc880f115c22c2f03103304694754c95595616566616886a96b171174e8108198888c88f0a1ca59a5ca74a89af1b09b11c2cc64ca9d10d11d4cd4dd55d5c23423642954954d6716766898d0a61a64ac9b19d64⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h22 : TetraIrreducible1Modes.m368.check models[0]! input22=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input23 : Chunk := ⟨192,
      wordBlock 12 37 0x74e8128aaa19a59a5cb11b14cd2cd4d1cd2cd4dd55d610f623023642954954d67267668a68e81a8d08d2a61a64ac9accb19b1ccaad12d14⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h23 : TetraIrreducible1Modes.m368.check models[0]! input23=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input24 : Chunk := ⟨193,
      wordBlock 12 36 0x31067071174981283289a8aa8f2a19a59aceb11c2ac8dcd5d10d11d610f50f623023642954854967168a68e81a8d08d2a61ac9b19caa⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h24 : TetraIrreducible1Modes.m368.check models[0]! input24=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input25 : Chunk := ⟨194,
      wordBlock 12 48 0x3144194695616316616a97498108198308888ca8f2a19a59a5ca74ae4b11b14c62c64ca9cd2cd4d1ad1cd2cd610f62304295485496726766898d08d2a61a64ac9accb19b1cd12d14⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h25 : TetraIrreducible1Modes.m368.check models[0]! input25=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input26 : Chunk := ⟨195,
      wordBlock 12 40 0x66166281283289a8aa8d18f2a1caf4b11b14c8dd1cd2cd4cd4dd54d55d5c0f523023454854d67167268a81a8d2a61a64ac9accb19b1ccaad12d14d64⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h26 : TetraIrreducible1Modes.m368.check models[0]! input26=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input27 : Chunk := ⟨0,
      wordBlock 12 46 0xf115c1aa3a23a33a554b54c54e68d79581e8d18d58d6a66aced13d630f50f615b15e1ab1ad23642d67668968e79281ba63a64ac9b1bcadd12d15d6423142a79381cacdd66⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h27 : TetraIrreducible1Modes.m374.check models[0]! input27=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input28 : Chunk := ⟨1,
      wordBlock 12 60 0x71681382b95ba1ba1ca8cba4ca4d2ad4c46246a65366374b88c89c95ca75a8dba5c66d1ed4ed56d5e15c3a542b54b54c54e67568c68d79581e8d6aceb1ed630f615b15e1ad2363a467681b8d2a63a64cadd12d6481ca65d16d66 ++
      wordBlock 12 8 0x836c2b11e1663164755ad652⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h28 : TetraIrreducible1Modes.m374.check models[0]! input28=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input29 : Chunk := ⟨3,
      wordBlock 12 60 0x4c96316367167897aa992af1d2a2f139146a5625aa8cc95ca8dad5ae5af5c66c8eca6cd6d1e0f115c1aa2353a254c68d81e8d18d58d6a62a66b1e0f50f62363a442d54967668968e7917928d2ac9acccadd12d62d64231acdd16 ++
      wordBlock 12 5 0xa1e11e31e431435⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h29 : TetraIrreducible1Modes.m374.check models[0]! input29=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

theorem span368 : TetraIrreducible1Modes.m368.Ranked models[0]! TetraPrefixes.p22 88 115 :=
  (((((ModeRow.Ranked.leaf (j:=88) (ids:=TetraPrefixes.p22) input0 (by decide +kernel) h0).append ((ModeRow.Ranked.leaf (j:=89) (ids:=TetraPrefixes.p22) input1 (by decide +kernel) h1).append (ModeRow.Ranked.leaf (j:=90) (ids:=TetraPrefixes.p22) input2 (by decide +kernel) h2))).append ((ModeRow.Ranked.leaf (j:=91) (ids:=TetraPrefixes.p22) input3 (by decide +kernel) h3).append ((ModeRow.Ranked.leaf (j:=92) (ids:=TetraPrefixes.p22) input4 (by decide +kernel) h4).append (ModeRow.Ranked.leaf (j:=93) (ids:=TetraPrefixes.p22) input5 (by decide +kernel) h5)))).append (((ModeRow.Ranked.leaf (j:=94) (ids:=TetraPrefixes.p22) input6 (by decide +kernel) h6).append ((ModeRow.Ranked.leaf (j:=95) (ids:=TetraPrefixes.p22) input7 (by decide +kernel) h7).append (ModeRow.Ranked.leaf (j:=96) (ids:=TetraPrefixes.p22) input8 (by decide +kernel) h8))).append (((ModeRow.Ranked.leaf (j:=97) (ids:=TetraPrefixes.p22) input9 (by decide +kernel) h9).append (ModeRow.Ranked.leaf (j:=98) (ids:=TetraPrefixes.p22) input10 (by decide +kernel) h10)).append ((ModeRow.Ranked.leaf (j:=99) (ids:=TetraPrefixes.p22) input11 (by decide +kernel) h11).append (ModeRow.Ranked.leaf (j:=100) (ids:=TetraPrefixes.p22) input12 (by decide +kernel) h12))))).append ((((ModeRow.Ranked.leaf (j:=101) (ids:=TetraPrefixes.p22) input13 (by decide +kernel) h13).append ((ModeRow.Ranked.leaf (j:=102) (ids:=TetraPrefixes.p22) input14 (by decide +kernel) h14).append (ModeRow.Ranked.leaf (j:=103) (ids:=TetraPrefixes.p22) input15 (by decide +kernel) h15))).append (((ModeRow.Ranked.leaf (j:=104) (ids:=TetraPrefixes.p22) input16 (by decide +kernel) h16).append (ModeRow.Ranked.leaf (j:=105) (ids:=TetraPrefixes.p22) input17 (by decide +kernel) h17)).append ((ModeRow.Ranked.leaf (j:=106) (ids:=TetraPrefixes.p22) input18 (by decide +kernel) h18).append (ModeRow.Ranked.leaf (j:=107) (ids:=TetraPrefixes.p22) input19 (by decide +kernel) h19)))).append (((ModeRow.Ranked.leaf (j:=108) (ids:=TetraPrefixes.p22) input20 (by decide +kernel) h20).append ((ModeRow.Ranked.leaf (j:=109) (ids:=TetraPrefixes.p22) input21 (by decide +kernel) h21).append (ModeRow.Ranked.leaf (j:=110) (ids:=TetraPrefixes.p22) input22 (by decide +kernel) h22))).append (((ModeRow.Ranked.leaf (j:=111) (ids:=TetraPrefixes.p22) input23 (by decide +kernel) h23).append (ModeRow.Ranked.leaf (j:=112) (ids:=TetraPrefixes.p22) input24 (by decide +kernel) h24)).append ((ModeRow.Ranked.leaf (j:=113) (ids:=TetraPrefixes.p22) input25 (by decide +kernel) h25).append (ModeRow.Ranked.leaf (j:=114) (ids:=TetraPrefixes.p22) input26 (by decide +kernel) h26))))))

theorem span374 : TetraIrreducible1Modes.m374.Ranked models[0]! TetraPrefixes.p21 0 3 :=
  ((ModeRow.Ranked.leaf (j:=0) (ids:=TetraPrefixes.p21) input27 (by decide +kernel) h27).append ((ModeRow.Ranked.leaf (j:=1) (ids:=TetraPrefixes.p21) input28 (by decide +kernel) h28).append (ModeRow.Ranked.leaf (j:=2) (ids:=TetraPrefixes.p21) input29 (by decide +kernel) h29)))


end Seven.GateBits.TetraIrreducible1Rows3
