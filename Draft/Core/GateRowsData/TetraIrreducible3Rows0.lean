module

public import Draft.Core.GateComputedColumn
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.TetraIrreducible3Modes
public import Draft.Core.GateRowsData.TetraPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.TetraIrreducible3Rows0

def input0 : Chunk := ⟨0,
      wordBlock 12 58 0x675b1ecab27327548b48e4ab4ae6cc91591691d91eb62d910730750ab0ae11d11e286505716843a8bc650f315d1ae30430644144568e791796882883a63acbaccd15d62d652442464814856ce6d6902903b4bb63d95da5⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : TetraIrreducible3Modes.m610.check models[0]! input0=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input1 : Chunk := ⟨1,
      wordBlock 12 60 0x3ae44354c6828cb8d68f3af3b1ec84d2cd55d5d26327227348c48e4ac4ae6cc91591691d91e0730ae11d11e284286505716842843a8cc620f315d1ae30430667268e796882a63acbacccacd15d652442464856ce6d6903b4cda2 ++
      wordBlock 12 1 0x95d⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : TetraIrreducible3Modes.m610.check models[0]! input1=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input2 : Chunk := ⟨3,
      wordBlock 12 60 0x6756ae78e7ae8d18f2a59ad1d02d04d11d2cd4c26226527227548c48e4ac4ae6cc911919b62d910750ae501711842a8cc62c651ae30444144567268e791796882accb19cacd622442464814856d16f2902b4cb59d95da2da5dac ++
      wordBlock 12 10 0x5aec5515919e1a53a23a547554c559⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : TetraIrreducible3Modes.m610.check models[0]! input2=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input3 : Chunk := ⟨7,
      wordBlock 12 60 0x41d43554c54e6826b27ae833af3cabd0248b4ab6cc6f591591db5eb62d91dab50563274ea8bba3cd50f30f515e1ab1ae791796882883acbaccd15d62d6501d02b0330354856ce6d16d66f2902903b4bb4cb59b63d95da2da5dac ++
      wordBlock 12 1 0x232⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : TetraIrreducible3Modes.m610.check models[0]! input3=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input4 : Chunk := ⟨8,
      wordBlock 12 59 0x22e3a354e68c6b281e8328f28f3af3b0cca2d04d2cd4cd5d03248c4ac4ae6cc90591591db5eda3dab0ae11d284286505632a8cba30f315d15e1ab1ae30468e796882acbacccacd15d6501e02e4856ce6d66f2b4bb4cb63dac⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : TetraIrreducible3Modes.m610.check models[0]! input4=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input5 : Chunk := ⟨9,
      wordBlock 12 60 0x56568168c78e7ae82b8338d18d68f3ad1ae3af3c8cd04d2cd5d01948b48c4ab4ac6f591591db5ed910ab11d28450574ea19a8ba8ccd50f30f515d15e1ae304791796883acbcacd15d6502b0334814856ce6d16d6b4cb59d95da5 ++
      wordBlock 12 6 0x2333963a53ae41954e⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : TetraIrreducible3Modes.m610.check models[0]! input5=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input6 : Chunk := ⟨10,
      wordBlock 12 59 0x3963a554e7ae81e8328d58d68f2acead1b01b11d2c03248448c4ac4ae6f5911919b5eb62d910ae28428650163271174ea8ccd50f515d15e1ae30468e791796882b19cacd62d6501e02e4816ce6d16d66f2902b4cb59d95da5⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : TetraIrreducible3Modes.m610.check models[0]! input6=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input7 : Chunk := ⟨11,
      wordBlock 12 60 0x42b42e54b6b281e8328338f2af3b03d02d1dd5d48b48e4ab4ae6f591591db62dab11d286505632a19a8bba3cd50f30f515d1ab68e882883acbd15d62d6501d01e02b02e0330354814856ce6d16d66f2902903b4bb63d95da2da5 ++
      wordBlock 12 2 0x3a23a5⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : TetraIrreducible3Modes.m610.check models[0]! input7=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input8 : Chunk := ⟨12,
      wordBlock 12 60 0x54e5596b278e7ae81982b8d68f3af3cabd04d11d2c01948b48c4ab4ac6cc901911919b5eb62da3dab28450171174ea19a8ba8cba30f315e1ab1ae304796882883acbaccb19cacd6202b0334816ce6d16d6902b4bb4cb59b63dac ++
      wordBlock 12 3 0x3a33ae419⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h8 : TetraIrreducible3Modes.m610.check models[0]! input8=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input9 : Chunk := ⟨13,
      wordBlock 12 60 0x3a341d4355656b27957a282b8d58f2af3cab48c4ab4ac6d56f591191591991db62dab0ab11d284505632711a8cba30f30f515d1ab304882883acbb19cacd15d62d6501d02b0330354814856f2902903b4bb4cb59b63d95da2da5 ++
      wordBlock 12 1 0x732⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h9 : TetraIrreducible3Modes.m610.check models[0]! input9=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input10 : Chunk := ⟨21,
      wordBlock 12 60 0x88b8aba59ca5cabd04d1dd2c26527548b4ab91591691d91eb5eb62da3dab0750ab11d11e50571674ea19a8bba3c2cc6515d15e1ab1ae304306441445796882883d15d62d6501d01e02b02e033035246485902903b4bb59b63dac ++
      wordBlock 12 3 0x67581e833⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h10 : TetraIrreducible3Modes.m610.check models[0]! input10=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input11 : Chunk := ⟨22,
      wordBlock 12 60 0x68c78e7ae81d81e82b832833885a44b1ec84c8cca5d2cd5526527548c4ac91591691d91edab07511e284505632716a8cba3c2cc6515d1ab1ae304306445796cacd15d6501d01e02b02e033035244485902903b4cd95da2da5dac ++
      wordBlock 12 13 0x1337328453963a23a33ae42b42e47554c55d675⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h11 : TetraIrreducible3Modes.m610.check models[0]! input11=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input12 : Chunk := ⟨23,
      wordBlock 12 60 0x79581981e82b833885a59b04b0cc85c8cd04d05d2cd4c2632652732754ac90591591db5e07307511d28450574e843a19a8cc2cc6515d15e304441445a63cacd15d6501d01e02b02e033035244246485b4bb4cb59b63d95da5dac ++
      wordBlock 12 12 0x2333843a542c43547554e55d56565167568c⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h12 : TetraIrreducible3Modes.m610.check models[0]! input12=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input13 : Chunk := ⟨24,
      wordBlock 12 60 0x1653a267578e7a27ae81981d81e832a59b1ed55d5d24526527548c4ac90191191691991eb5eb6207511e28450163271171674ea19a8cc6515d15e1ae304306441445796882b19cacd62d6501d01e02e035246481902b4cb59da2 ++
      wordBlock 12 1 0x955⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h13 : TetraIrreducible3Modes.m610.check models[0]! input13=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input14 : Chunk := ⟨25,
      wordBlock 12 57 0x95d5656416b27ae81e82b83388b8aba59a73c85cabd5d24326327348b4ab91591691d91eb620730ab11d11e505632716843a19a8b15d1ae306441796882883a63d15d62d6501e02b02e033485902903b4bb59b63da2⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h14 : TetraIrreducible3Modes.m610.check models[0]! input14=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input15 : Chunk := ⟨26,
      wordBlock 12 60 0x54c6b278e7ae81e82b833b1ec84d04d11d2cd4c24326327348448c4ac91191691991eb62da3dab07311e284501711716843a19a8cba3c2c1ab1ae304306441796882a63b19cacd6201e02b02e033481902903b4bb4cb59b63dac⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h15 : TetraIrreducible3Modes.m610.check models[0]! input15=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input16 : Chunk := ⟨27,
      wordBlock 12 60 0x47554b54c56567568c6b279581d8aba44b11cabd1102c26527548b48c4ab4ac91191591991db620750ab11d284501505711a8cc2cc6515d304445882883b19cacd15d62d6501d035244481485902903b4bb4cb59b63d95da5dac ++
      wordBlock 12 4 0x732aa31a5435⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h16 : TetraIrreducible3Modes.m610.check models[0]! input16=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input17 : Chunk := ⟨49,
      wordBlock 12 60 0x95315a16317519519e1a931e3344694756756a97a989a8abaf4b13b14b1ecabd1ad4dd5a6cc6f4b5ab62d91da90750ab11e2f45a974a95aba1cd43a654d68a68e7918d3a61a63accd14d15d6226627448d4a96ce91391ab63d95 ++
      wordBlock 12 5 0x6b5a5ed2b2e658d⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h17 : TetraIrreducible3Modes.m610.check models[0]! input17=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input18 : Chunk := ⟨50,
      wordBlock 12 60 0x6706747907a688a8a8a62a74ad4ae3af4b14b18b1ec8dca2d54d55d606d46f4b48b58b60d90da0da811e2f43605a8958990a8cc62cd43a03a654854d68a68e8d3a63accd14d1526026627027448848d4a86ce910913918b4cda2 ++
      wordBlock 12 7 0xd317519e31e334470666⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h18 : TetraIrreducible3Modes.m610.check models[0]! input18=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input19 : Chunk := ⟨52,
      wordBlock 12 60 0x7a98a88ca8d1a66a74ad4af4b11b14b1ac8dca8d1ad4ad54d5a6f4911b5ada0da8da90752f45a85a971174a95a990a8cba1c62cd43a03a668a68e791a61accd14d6226026627027448848d4a84a96ca6d191ab4cb61d94d95da2 ++
      wordBlock 12 11 0x15a1a61a931433447554c561670675790⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h19 : TetraIrreducible3Modes.m610.check models[0]! input19=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input20 : Chunk := ⟨56,
      wordBlock 12 60 0x39442b4355617a98138abae3af4b13b1ac8dca2cabd4d01a4ab6f46f5b5ab5eda9dab0ab2f43664cd5a974e95a993ba3cd4cd50f515e1ab3a654d68a79181a8d3accd15d6202b03548d6ca6ce6d191391ab4cb61b63d94d95da2 ++
      wordBlock 12 13 0x3356b5d2b02335e715aa30f416619e1a61a9235⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h20 : TetraIrreducible3Modes.m610.check models[0]! input20=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input21 : Chunk := ⟨57,
      wordBlock 12 60 0x6301a62267947a6830b14b18ca2ca8d60d6301a6d06d46f06f4915b58b5eda3dab2f02f43603664c874e958993a8cba3cd415e1ab2303a642854854d68a68e81881a8d08d3accd14d1501e48848d4a86ca6ce910918b4cb63d94⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h21 : TetraIrreducible3Modes.m610.check models[0]! input21=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input22 : Chunk := ⟨58,
      wordBlock 12 55 0x7a98f0aceb0cb18c8dca9cabd60d616d06f06f5915b58b5eb66da1da90ab2f03603664cd5a974ea8cba1cd50f515e2303a642842954854d7918188d08d3d14d1502b48848d4a84a96ce6d1910918b4cb61d95⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h22 : TetraIrreducible3Modes.m610.check models[0]! input22=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input23 : Chunk := ⟨59,
      wordBlock 12 52 0x8a88d5aceca8d5a01a48e6d06f06f5911b5ab5eb66da92f03664c84cd5a971174a74e95aa8cba1cd50f515e2303a642854d68a68e79181881a8d0d14d6201e4884a84a96ca6ce6d191ab4cb61d95⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h23 : TetraIrreducible3Modes.m610.check models[0]! input23=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input24 : Chunk := ⟨60,
      wordBlock 12 56 0x1631752283a26a988a8abac8c8dca8ca9d1ad5a0296d06f06f5b4ab5ab62dab2f04cd74a95a993ba30f51ab23042842954d68a68e81881a8d08d3d15d6201e02b03548848d4a84a96ca6ce6d191391ab63d95da2⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h24 : TetraIrreducible3Modes.m610.check models[0]! input24=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input25 : Chunk := ⟨61,
      wordBlock 12 54 0x14e54e5616a98988abac8c8cca80296d06f06f4911b5ab5ed93da3dab2f02f43664c871174a74e95a993a8cba315e1ab2303a642842968a8188d08d3accd14d6202b4884a84a96ce6d191ab4cb61b63d94⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h25 : TetraIrreducible3Modes.m610.check models[0]! input25=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input26 : Chunk := ⟨62,
      wordBlock 12 60 0x6a979581382b8a8acaad3ae3b18b1ac8dca8ca9cabd4dd6001a6cd6d56f5b48b58b5adab0ab3604cd71195895a993a8cba3cd50f51ab54854d68a81a8d3d14d15d6202b03548848d4a84a96ca91091391891ab4cb61b63d95da2 ++
      wordBlock 12 11 0x3abd292f5358710a1a3183343a342b560⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h26 : TetraIrreducible3Modes.m610.check models[0]! input26=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input27 : Chunk := ⟨70,
      wordBlock 12 60 0x31e46965167568d78e7947a681e82b88aa66b14b1ab1eca2cabd4dd5a0290342754abb4ab4eb5ab5ed93da3dab0750ab11e36674a74e95a993ba315e1ab2343a642954d68aa61d14d15d6201e02b03526648d91391ab61b63d94 ++
      wordBlock 12 6 0x6b5a5ed2b953b8c14e⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h27 : TetraIrreducible3Modes.m610.check models[0]! input27=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input28 : Chunk := ⟨71,
      wordBlock 12 57 0x6757957a2828830a60a74b14b1ab1eca8d6001a034b48b58b60da0da8dab07511e3605a8958993a8cba31ab2302343a03a642854854d81881ad14d1501e02b03526027027448848d4a891091391891ab4cd94d95da2⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h28 : TetraIrreducible3Modes.m610.check models[0]! input28=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input29 : Chunk := ⟨72,
      wordBlock 12 57 0x47567568d7947958888a8a74b0cb14b18ca8d61d63029915b58b5eda0da80753665a874e958990a8c15e2302343a042842954854d818a61a63d14d1501e02b03526026627027448848d4a8910918b4cb61b63d94d95⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h29 : TetraIrreducible3Modes.m610.check models[0]! input29=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

theorem span610 : TetraIrreducible3Modes.m610.Ranked models[0]! TetraPrefixes.p12 0 30 :=
  (((((ModeRow.Ranked.leaf (j:=0) (ids:=TetraPrefixes.p12) input0 (by decide +kernel) h0).append ((ModeRow.Ranked.leaf (j:=1) (ids:=TetraPrefixes.p12) input1 (by decide +kernel) h1).append (ModeRow.Ranked.leaf (j:=2) (ids:=TetraPrefixes.p12) input2 (by decide +kernel) h2))).append (((ModeRow.Ranked.leaf (j:=3) (ids:=TetraPrefixes.p12) input3 (by decide +kernel) h3).append (ModeRow.Ranked.leaf (j:=4) (ids:=TetraPrefixes.p12) input4 (by decide +kernel) h4)).append ((ModeRow.Ranked.leaf (j:=5) (ids:=TetraPrefixes.p12) input5 (by decide +kernel) h5).append (ModeRow.Ranked.leaf (j:=6) (ids:=TetraPrefixes.p12) input6 (by decide +kernel) h6)))).append ((((ModeRow.Ranked.leaf (j:=7) (ids:=TetraPrefixes.p12) input7 (by decide +kernel) h7).append (ModeRow.Ranked.leaf (j:=8) (ids:=TetraPrefixes.p12) input8 (by decide +kernel) h8)).append ((ModeRow.Ranked.leaf (j:=9) (ids:=TetraPrefixes.p12) input9 (by decide +kernel) h9).append (ModeRow.Ranked.leaf (j:=10) (ids:=TetraPrefixes.p12) input10 (by decide +kernel) h10))).append (((ModeRow.Ranked.leaf (j:=11) (ids:=TetraPrefixes.p12) input11 (by decide +kernel) h11).append (ModeRow.Ranked.leaf (j:=12) (ids:=TetraPrefixes.p12) input12 (by decide +kernel) h12)).append ((ModeRow.Ranked.leaf (j:=13) (ids:=TetraPrefixes.p12) input13 (by decide +kernel) h13).append (ModeRow.Ranked.leaf (j:=14) (ids:=TetraPrefixes.p12) input14 (by decide +kernel) h14))))).append ((((ModeRow.Ranked.leaf (j:=15) (ids:=TetraPrefixes.p12) input15 (by decide +kernel) h15).append ((ModeRow.Ranked.leaf (j:=16) (ids:=TetraPrefixes.p12) input16 (by decide +kernel) h16).append (ModeRow.Ranked.leaf (j:=17) (ids:=TetraPrefixes.p12) input17 (by decide +kernel) h17))).append (((ModeRow.Ranked.leaf (j:=18) (ids:=TetraPrefixes.p12) input18 (by decide +kernel) h18).append (ModeRow.Ranked.leaf (j:=19) (ids:=TetraPrefixes.p12) input19 (by decide +kernel) h19)).append ((ModeRow.Ranked.leaf (j:=20) (ids:=TetraPrefixes.p12) input20 (by decide +kernel) h20).append (ModeRow.Ranked.leaf (j:=21) (ids:=TetraPrefixes.p12) input21 (by decide +kernel) h21)))).append ((((ModeRow.Ranked.leaf (j:=22) (ids:=TetraPrefixes.p12) input22 (by decide +kernel) h22).append (ModeRow.Ranked.leaf (j:=23) (ids:=TetraPrefixes.p12) input23 (by decide +kernel) h23)).append ((ModeRow.Ranked.leaf (j:=24) (ids:=TetraPrefixes.p12) input24 (by decide +kernel) h24).append (ModeRow.Ranked.leaf (j:=25) (ids:=TetraPrefixes.p12) input25 (by decide +kernel) h25))).append (((ModeRow.Ranked.leaf (j:=26) (ids:=TetraPrefixes.p12) input26 (by decide +kernel) h26).append (ModeRow.Ranked.leaf (j:=27) (ids:=TetraPrefixes.p12) input27 (by decide +kernel) h27)).append ((ModeRow.Ranked.leaf (j:=28) (ids:=TetraPrefixes.p12) input28 (by decide +kernel) h28).append (ModeRow.Ranked.leaf (j:=29) (ids:=TetraPrefixes.p12) input29 (by decide +kernel) h29))))))


end Seven.GateBits.TetraIrreducible3Rows0
