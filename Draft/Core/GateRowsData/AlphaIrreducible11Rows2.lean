module

public import Draft.Core.GateRowsData.Suffix211111
public import Draft.Core.GateRowsData.Suffix31111
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.AlphaIrreducible11Modes
public import Draft.Core.GateRowsData.AlphaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.AlphaIrreducible11Rows2

def input0 : Chunk := ⟨62,
      wordBlock 15 60 0x7234e569cc9b9957334ea2dda63b637744f2b1ecabda2a06b43ca88cd11aa3575216a54d4c5a99b540ea845529ade55c46c81d910b9597442e88e035c15382b307ae11ac23b84af09ae159c5078a1715062b4c6098d8f242e548cc659a2b441ea8cd633ad335acb0ab6356e20ea82e360 ++
      wordBlock 15 44 0x62e8e509eb03d65a3554b8eac1d70c62bac5d58ceb95072b0e565cc13b607ac4f695ed5511ca99753aeac2d6caae216466e115c2abb4776ab0796332d233ac735a46b4bd6c0c2a5a4434a97034e209c42b89a⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : AlphaIrreducible11Modes.m1067.check models[1]! input0=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

def input1 : Chunk := ⟨70,
      wordBlock 15 60 0x633cc6b19233445690ae115c23389a7206e569cc1b99374b2e985d45bb5976c6ee3280f502ba06b417a88d511da26b46ae9235306a8535106a34d503b20770b2e2add14ba5980af05ae11dc2b3856b11a6285c6698d1b1b16363c6cd9a2b3a56772d6b2c1d5c41d11eaa0b82af08f615e ++
      wordBlock 15 41 0x3d61af28e519eb2d583af1d5e5b551342972b2e659e2abd627b29447289a51aca35d48d293ad504ab5756b2b875716ae65718705962a2c5658d97214e60ed227aa8f5a5eb61d6c4c07981ab15e⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : AlphaIrreducible11Modes.m1067.check models[1]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

def input2 : Chunk := ⟨71,
      wordBlock 15 60 0x6158c6b18d7326064e8ce81a22b4857034e115c2838857220e469cc1b993732ae981dc63ba07958f655ed1501ea05741d288d511da26b4982a81d903b8597156e32dd10bb45807b05660b5c23584af0aee175c5098a171506374cc659c573a66a8cd698c1d58d5b990a0eb447aa22e360 ++
      wordBlock 15 41 0x578eaf215e57550315d72b0e619ccb3a2378c0f195ed05134a35948d2a545504ab0b5622ad5d5acae1d5c42b8b5732bb578ad71b2e4a8ca99983b33a6750cee99dd74ac6a88d691ad735b03074⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : AlphaIrreducible11Modes.m1067.check models[1]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

def input3 : Chunk := ⟨72,
      wordBlock 15 60 0x60e6c1d185ab15e6358ce81a42b845708ce215ccaba1974b2e981db1bcac7b2af6b2815d035a0bd41ae88ed135a4c149d2a14d441a8875422c885c2cba29807b015e035c15982d70ace234c48d89831426285c5418cd31b1e366ca919d335a66b5960eae10dcc83a8caa0b74570af6360 ++
      wordBlock 15 42 0x2bc4578cae115c32b8a5734af215e5755034a870a2e50ddce3da07b4b447289a51aca9515412a86d585ab1156a2ad65710b3217146e30e365c95192b33076671d231a57b5446b48d697ad8180f306b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : AlphaIrreducible11Modes.m1067.check models[1]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

def input4 : Chunk := ⟨73,
      wordBlock 15 60 0xd6c3ad8981ab0ac62bcc6798d733a0688ad2a5c0d38467104e469cad3a1974c2ee89e56501ea06b417a88cd11aa48d4c1aa14d441a88d5406a835711b2217196e88e035c15382b308d615ac5098ad31826334c68d8d8b1b36374cc659c433a66751d698e641d465075a23d847b0af674e ++
      wordBlock 15 41 0x3c61a3555c32b98d78eaf215e5b550eaa260e2e565ccb3c5578caf589ec83da0a23944ca89a51aea4eb5412a86552cab1156a2b875710ae6570a6e28dd90bb4176ab05562a2c5658d171b2e775⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : AlphaIrreducible11Modes.m1067.check models[1]! input4=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

def input5 : Chunk := ⟨74,
      wordBlock 15 60 0xd6b5ad835b1301e6056c1ad839b0b5633cc6b99d0381a7134e441c8d395a7334e965d45bb597740ee89ed1502ba0d741ce88d511da26b49829835429a88351a6a81e01ec05782d709ae159c2b58a0f142e303c60b8d8f319668ace219d47441eb597086e641d31d11eaa0b745708f6360 ++
      wordBlock 15 40 0x78a146aabc75790af2daa898aeb853730ce659d453ba678c0f589ec83da0a26546ba9385408a8575622ad4570eae215c56b8b5732b20d71a70556282c5458acb1b2e671d2b3aa8f5a46b4b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : AlphaIrreducible11Modes.m1067.check models[1]! input5=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

def input6 : Chunk := ⟨75,
      wordBlock 15 60 0x60e6c2a58d632606952e141c41395a7306e64dd0cba5974c0f2b1ed6501ea05741ae839d11aa35749829835429a883510ea54d501aa0754a6b88dc63ba23807b054e119c23585670ad6234c4c18a1315a6303c6698d8f2a4668cce1d9c5b399695ad519ad335acb84374c6ee8e88f6360 ++
      wordBlock 15 50 0x2bca3c507ac1560eb865734af1d5e5b550b5ac72a0e561cacb986732ce679db13b8b78c0f18deb13d94a06741c688e5133a26946b28d75234a4e15412a8655abab596446eca5da3c1658a8b1596343cc1dad235a5eb5ad6b9ad8180f302b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : AlphaIrreducible11Modes.m1067.check models[1]! input6=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

def input7 : Chunk := ⟨76,
      wordBlock 15 60 0x6740d115a4434a9708ae215cad39957516ea8ddacbb8c7740f2b1ed65074a233446a88ed135a4c152a6a80d503ae236442e165d10bb2b80d7054e0b5c233846b095e135c2b3856b11a6283c5098a1715062b4c6078d8b1b1e548cd199c573a46883d519ad3183ab88373215116a82e360 ++
      wordBlock 15 37 0x5788af195c32bc8579562bae561cacbc657ac4f641ed03da5a0bb46b2a145468aa095436ac2d588ab5156b2b885990c6cb9dd348ceb48d697ad6b5b030746158c2d58d63274⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : AlphaIrreducible11Modes.m1067.check models[1]! input7=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

def input8 : Chunk := ⟨0,
      wordBlock 15 25 0x1a1d4c66b456617142b2a0a56acb1a1a1a36346e8931a26744e98a069421a95e585308d614342f5943530a6654ccd1⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h8 : AlphaIrreducible11Modes.m1069.check models[1]! input8=true := by
  apply ModeRow.check_shared (columns := Suffix31111.fits)
  all_goals decide +kernel

def input9 : Chunk := ⟨1,
      wordBlock 15 38 0xa4715852b545e4cc0f199534186870d0e9b1d36986e95319a6734d9ca4154ae2c2a585cb68a121c26384e90b1a1b1c485891d133a3474acd984530aa66b26344ce89d3140f295e⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h9 : AlphaIrreducible11Modes.m1069.check models[1]! input9=true := by
  apply ModeRow.check_shared (columns := Suffix31111.fits)
  all_goals decide +kernel

def input10 : Chunk := ⟨3,
      wordBlock 15 28 0x299c5614ad5291a52b8b4556caada2848d2d325d14cae285250b0a829a1934346c68dd126324c689d3140d4235850b0bd66164cd1⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h10 : AlphaIrreducible11Modes.m1069.check models[1]! input10=true := by
  apply ModeRow.check_shared (columns := Suffix31111.fits)
  all_goals decide +kernel

def input11 : Chunk := ⟨7,
      wordBlock 15 29 0x291a5b452e8e631cda328565414ad596342f2a6868d0f1b1a374498d131aa6744e98a069421ac2b58c6b58e50f4a8e985730b2654ccd5⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h11 : AlphaIrreducible11Modes.m1069.check models[1]! input11=true := by
  apply ModeRow.check_shared (columns := Suffix31111.fits)
  all_goals decide +kernel

def input12 : Chunk := ⟨8,
      wordBlock 15 35 0x131b0c8a9a1c351ca4554ae299558d8b5996d5c486899d28725af4ba398c7335a6d1942c2a0a58c8b1a1a1e374698c931a26744e989d39631ca1e951d2b3a615cc2c⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h12 : AlphaIrreducible11Modes.m1069.check models[1]! input12=true := by
  apply ModeRow.check_shared (columns := Suffix31111.fits)
  all_goals decide +kernel

def input13 : Chunk := ⟨9,
      wordBlock 15 33 0x44cd98cc6a38dd2a81c51aaa4554ae299559a2b4556b3402b890b2a36566cb4c982b30b8a1595052b5658d4d0ca6354e9cb0a650f4a8e985332a6668ccd5⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h13 : AlphaIrreducible11Modes.m1069.check models[1]! input13=true := by
  apply ModeRow.check_shared (columns := Suffix31111.fits)
  all_goals decide +kernel

def input14 : Chunk := ⟨10,
      wordBlock 15 37 0x444698cc52a4ad5174e351c6b39019215e4e2a9e5542228d152b8b3456b32d95890d123a2674a22953d2b365a64b5e982a50a4b191715343c6e8931aa74e50332a3a614ccd5⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h14 : AlphaIrreducible11Modes.m1069.check models[1]! input14=true := by
  apply ModeRow.check_shared (columns := Suffix31111.fits)
  all_goals decide +kernel

def input15 : Chunk := ⟨11,
      wordBlock 15 32 0x343aa45548d2da2806512a62674a1d94c72a365b1cba2974730aa631cd6328525414ad596322e2a6868d8d1ba24c6a9d3940d28435856b18e615ccd5⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h15 : AlphaIrreducible11Modes.m1069.check models[1]! input15=true := by
  apply ModeRow.check_shared (columns := Suffix31111.fits)
  all_goals decide +kernel

def input16 : Chunk := ⟨12,
      wordBlock 15 34 0x2240cc6c99cc560cb08a63352b8b1b16b344a994c72d7a631ccd69ac650b0a8195ab2c686868d0f1ba2374698d133a274c4e9ca065615ac2c5ac72a3a615cc2c⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h16 : AlphaIrreducible11Modes.m1069.check models[1]! input16=true := by
  apply ModeRow.check_shared (columns := Suffix31111.fits)
  all_goals decide +kernel

def input17 : Chunk := ⟨13,
      wordBlock 15 34 0x1408a905522aa4694ae2995806512a65064a6395332b365a64b639855318e6b1cda228585414ad59a1934346c68dd11ba34c6498d540ca8435856b18e615ccd5⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h17 : AlphaIrreducible11Modes.m1069.check models[1]! input17=true := by
  apply ModeRow.check_shared (columns := Suffix31111.fits)
  all_goals decide +kernel

def input18 : Chunk := ⟨21,
      wordBlock 15 28 0x52a688d5481a91552b8b6ae631ccd69ac650aca8195052b566868d0f1b1a37446e8d40d284652bcb0ae11ac28585eb286a5474c2c⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h18 : AlphaIrreducible11Modes.m1069.check models[1]! input18=true := by
  apply ModeRow.check_shared (columns := Suffix31111.fits)
  all_goals decide +kernel

def input19 : Chunk := ⟨22,
      wordBlock 15 34 0xcc19a8d52a65614c0f191a34186870d8e9ba53b5688d5481a91552b8a6556b32dab80572d32631ccae9ac73688a16281a5086a5796164234846b0bd6615ccd5⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h19 : AlphaIrreducible11Modes.m1069.check models[1]! input19=true := by
  apply ModeRow.check_shared (columns := Suffix31111.fits)
  all_goals decide +kernel

def input20 : Chunk := ⟨23,
      wordBlock 15 33 0x1a8e363a6d39015a03542bc88d51b1a81c503aa111482a91552b8a656131c2f186c70e8e531cb6328586864d0f1ba358590a1a17aca1e951d2b3a6164cd5⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h20 : AlphaIrreducible11Modes.m1069.check models[1]! input20=true := by
  apply ModeRow.check_shared (columns := Suffix31111.fits)
  all_goals decide +kernel

def input21 : Chunk := ⟨24,
      wordBlock 15 37 0x223152ac52a4ad51ace36bc80d511aa81151a2a5194ae2b4c5844b0a96d1423185e310a654f4acd9699308a6174cd628526868d0f1b1a3744a069423295e850b0bd650d4a1e⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h21 : AlphaIrreducible11Modes.m1069.check models[1]! input21=true := by
  apply ModeRow.check_shared (columns := Suffix31111.fits)
  all_goals decide +kernel

def input22 : Chunk := ⟨25,
      wordBlock 15 33 0x29135b548d8d481a9155844b0b96d142318487098e178c36388571216531ca8d959b308a6174cae99ac50aca8195ab34326c68dd11ba35034a1194af4a1a⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h22 : AlphaIrreducible11Modes.m1069.check models[1]! input22=true := by
  apply ModeRow.check_shared (columns := Suffix31111.fits)
  all_goals decide +kernel

def input23 : Chunk := ⟨26,
      wordBlock 15 36 0x52ad339881a15aa32068d8d408a903528cb6ae054c2318467090e254ca0c94c72d32631ccae99ad358ca14942c34326c68dd11ba35034a079421a95e5858b58e50ccc2b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h23 : AlphaIrreducible11Modes.m1069.check models[1]! input23=true := by
  apply ModeRow.check_shared (columns := Suffix31111.fits)
  all_goals decide +kernel

def input24 : Chunk := ⟨27,
      wordBlock 15 32 0x446a89d1408a903520aa4694a1a95c532aad8e13a42c5885712a6531cacd96c650aca8195ab34326c68dd11ba35032b0b211a423585eb286a6164cd5⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h24 : AlphaIrreducible11Modes.m1069.check models[1]! input24=true := by
  apply ModeRow.check_shared (columns := Suffix31111.fits)
  all_goals decide +kernel

def input25 : Chunk := ⟨49,
      wordBlock 15 36 0x33086070d46c54e8e9c5214b46178c303c6654dd2a633520ca4696172c655acd098e13ac28486c710ae2674a8d95953358a1595062c686c6931a26744e989d39422c234⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h25 : AlphaIrreducible11Modes.m1069.check models[1]! input25=true := by
  apply ModeRow.check_shared (columns := Suffix31111.fits)
  all_goals decide +kernel

def input26 : Chunk := ⟨50,
      wordBlock 15 31 0x6a20d461ac836306e95319a95c585cb44224444ac96992e826314cd69b2050b0a8315ac374098d133a274c503ca1154af2c6084690bca5444cd0⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h26 : AlphaIrreducible11Modes.m1069.check models[1]! input26=true := by
  apply ModeRow.check_shared (columns := Suffix31111.fits)
  all_goals decide +kernel

def input27 : Chunk := ⟨51,
      wordBlock 15 37 0x23664c169c20b841a8835186c60dd2a3634ce09b2140e28d05220a50d4ae2c2e58aab59a13ac2c685e10d8e1d0442c891112b226746d09439298266b142c2b585c40bc81ba0⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h27 : AlphaIrreducible11Modes.m1069.check models[1]! input27=true := by
  apply ModeRow.check_shared (columns := Suffix31111.fits)
  all_goals decide +kernel

def input28 : Chunk := ⟨52,
      wordBlock 15 36 0x46cca408a4415022b0a5620ad41a1c351876b1306291a5a20b5996caada085c10bc25314aca95c5318a6544cd69b2050b0a8315ac2c686c6931a26724e9908d21794c2c⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h28 : AlphaIrreducible11Modes.m1069.check models[1]! input28=true := by
  apply ModeRow.check_shared (columns := Suffix31111.fits)
  all_goals decide +kernel

def input29 : Chunk := ⟨53,
      wordBlock 15 40 0x46cc982d38414882a9c5614ad41788332a688cdd29da046c699cd364274b5220a4694caac2e58a0b4416b32da084e50bc21d0448589111a22531cb63985d318266b4ce228565419421ccd0⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h29 : AlphaIrreducible11Modes.m1069.check models[1]! input29=true := by
  apply ModeRow.check_shared (columns := Suffix31111.fits)
  all_goals decide +kernel

theorem span1067 : AlphaIrreducible11Modes.m1067.Ranked models[1]! AlphaPrefixes.p32 26 34 :=
  ((((ModeRow.Ranked.leaf (j:=26) (ids:=AlphaPrefixes.p32) input0 (by decide +kernel) h0).append (ModeRow.Ranked.leaf (j:=27) (ids:=AlphaPrefixes.p32) input1 (by decide +kernel) h1)).append ((ModeRow.Ranked.leaf (j:=28) (ids:=AlphaPrefixes.p32) input2 (by decide +kernel) h2).append (ModeRow.Ranked.leaf (j:=29) (ids:=AlphaPrefixes.p32) input3 (by decide +kernel) h3))).append (((ModeRow.Ranked.leaf (j:=30) (ids:=AlphaPrefixes.p32) input4 (by decide +kernel) h4).append (ModeRow.Ranked.leaf (j:=31) (ids:=AlphaPrefixes.p32) input5 (by decide +kernel) h5)).append ((ModeRow.Ranked.leaf (j:=32) (ids:=AlphaPrefixes.p32) input6 (by decide +kernel) h6).append (ModeRow.Ranked.leaf (j:=33) (ids:=AlphaPrefixes.p32) input7 (by decide +kernel) h7))))

theorem span1069 : AlphaIrreducible11Modes.m1069.Ranked models[1]! AlphaPrefixes.p312 0 22 :=
  (((((ModeRow.Ranked.leaf (j:=0) (ids:=AlphaPrefixes.p312) input8 (by decide +kernel) h8).append (ModeRow.Ranked.leaf (j:=1) (ids:=AlphaPrefixes.p312) input9 (by decide +kernel) h9)).append ((ModeRow.Ranked.leaf (j:=2) (ids:=AlphaPrefixes.p312) input10 (by decide +kernel) h10).append ((ModeRow.Ranked.leaf (j:=3) (ids:=AlphaPrefixes.p312) input11 (by decide +kernel) h11).append (ModeRow.Ranked.leaf (j:=4) (ids:=AlphaPrefixes.p312) input12 (by decide +kernel) h12)))).append (((ModeRow.Ranked.leaf (j:=5) (ids:=AlphaPrefixes.p312) input13 (by decide +kernel) h13).append ((ModeRow.Ranked.leaf (j:=6) (ids:=AlphaPrefixes.p312) input14 (by decide +kernel) h14).append (ModeRow.Ranked.leaf (j:=7) (ids:=AlphaPrefixes.p312) input15 (by decide +kernel) h15))).append ((ModeRow.Ranked.leaf (j:=8) (ids:=AlphaPrefixes.p312) input16 (by decide +kernel) h16).append ((ModeRow.Ranked.leaf (j:=9) (ids:=AlphaPrefixes.p312) input17 (by decide +kernel) h17).append (ModeRow.Ranked.leaf (j:=10) (ids:=AlphaPrefixes.p312) input18 (by decide +kernel) h18))))).append ((((ModeRow.Ranked.leaf (j:=11) (ids:=AlphaPrefixes.p312) input19 (by decide +kernel) h19).append (ModeRow.Ranked.leaf (j:=12) (ids:=AlphaPrefixes.p312) input20 (by decide +kernel) h20)).append ((ModeRow.Ranked.leaf (j:=13) (ids:=AlphaPrefixes.p312) input21 (by decide +kernel) h21).append ((ModeRow.Ranked.leaf (j:=14) (ids:=AlphaPrefixes.p312) input22 (by decide +kernel) h22).append (ModeRow.Ranked.leaf (j:=15) (ids:=AlphaPrefixes.p312) input23 (by decide +kernel) h23)))).append (((ModeRow.Ranked.leaf (j:=16) (ids:=AlphaPrefixes.p312) input24 (by decide +kernel) h24).append ((ModeRow.Ranked.leaf (j:=17) (ids:=AlphaPrefixes.p312) input25 (by decide +kernel) h25).append (ModeRow.Ranked.leaf (j:=18) (ids:=AlphaPrefixes.p312) input26 (by decide +kernel) h26))).append ((ModeRow.Ranked.leaf (j:=19) (ids:=AlphaPrefixes.p312) input27 (by decide +kernel) h27).append ((ModeRow.Ranked.leaf (j:=20) (ids:=AlphaPrefixes.p312) input28 (by decide +kernel) h28).append (ModeRow.Ranked.leaf (j:=21) (ids:=AlphaPrefixes.p312) input29 (by decide +kernel) h29))))))


end Seven.GateBits.AlphaIrreducible11Rows2
