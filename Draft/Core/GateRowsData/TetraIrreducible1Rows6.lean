module

public import Draft.Core.GateComputedColumn
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.TetraIrreducible1Modes
public import Draft.Core.GateRowsData.TetraPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.TetraIrreducible1Rows6

def input0 : Chunk := ⟨70,
      wordBlock 12 57 0x2a239e43547556167568d7a681e82b8aba66b1ecabd1ad5a1691b46957b4a4eb22d69d6b17519e22633440d65178e81389ab0cca2d5515e1ab2343a642954d68aa61d14d15d6216b3263b444d56964e893b23c95d22⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : TetraIrreducible1Modes.m394.check models[0]! input0=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input1 : Chunk := ⟨71,
      wordBlock 12 60 0x675a60a74b1ab1eca8d4d64c64d6946957b07b47b5895a48b22d6817519e22022633033440d46878a78e810813898b0cd54d551ab2302343a03a642854854d81881ad14d151b53203263b03b444844d568890a4cb23c94c95d22 ++
      wordBlock 12 2 0x460470⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : TetraIrreducible1Modes.m394.check models[0]! input1=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input2 : Chunk := ⟨72,
      wordBlock 12 53 0xc8d1b46946957b07b47b5895b20d20d68d69d6b17522022633440d469651810813898b0cd54d5515e2302343a042842954854d818a61a63d14d1516b1b53203b03b444844d56856964e890a4cc94c95⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : TetraIrreducible1Modes.m394.check models[0]! input2=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input3 : Chunk := ⟨73,
      wordBlock 12 60 0x418675828990b14b18b1ab1ec8aca9d1ad5a1697b0891a4eb26d20d6917519e22022633033440840d46965178a78e81089ab0cca2d54d5515e2303a03a642842954d68a81881aa61d14d623203263b044d56964e691b21c94d22⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : TetraIrreducible1Modes.m394.check models[0]! input3=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input4 : Chunk := ⟨74,
      wordBlock 12 59 0x418461470990b13b1ab1ecabd1ad4ad4dd5a1696486957b0a48b22d68d69d6b17519e22022633040865178e81081389aca2d552303a03a642842954854d68a81881aa61a63d15d6216b3203263b0448568569893b23c95d22⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : TetraIrreducible1Modes.m394.check models[0]! input4=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input5 : Chunk := ⟨75,
      wordBlock 12 60 0x15a4304614706706a982882bb1ec8aca9d1ad4cd601691b46487b4891a48d68d69d6b19e22022633440865178e81081389ab0cca2d541ab2302343a642842954868a818a61a63d14d6216b3263b4448568569691b21b23c94d22⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : TetraIrreducible1Modes.m394.check models[0]! input5=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input6 : Chunk := ⟨76,
      wordBlock 12 57 0x460a60a74b14b1aca9d4d64d7b07b47b5a48d68d69d6b17522033033440d46881089889ab0cca2d54d552302343a042854854d68a818d14d15d6216b1b53203b03b444844d568569691890893a4cb21b23c94c95d22⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : TetraIrreducible1Modes.m394.check models[0]! input6=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input7 : Chunk := ⟨0,
      wordBlock 12 60 0x44e56b56c56e64c78b8918958968d98dd8dea4eae5b22c91d23d560f515e1ab68ea63d150dd0de16b16e1b31b520420640140564e6736916967b2802803a4ba4cad9b1db23c95caed22d25d6c20140264b7b3804addb25c96d6e ++
      wordBlock 12 1 0x3b5⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : TetraIrreducible1Modes.m400.check models[0]! input7=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input8 : Chunk := ⟨1,
      wordBlock 12 60 0x8858c28d6a62aceb1ed6316c2033223b540340440644b44c44e56b56c56e64c6957b58068958dea4ea5dadeb22d2ed56d6b15e306445672a63cac0de16b16e1b520420644264e673803884a4ba4ca65c95d16d22d6c64b804d6e ++
      wordBlock 12 23 0x71689dae24625028acba5d5e1732333023843a542b42c42e54b54c54e65668c79581e⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h8 : TetraIrreducible1Modes.m400.check models[0]! input8=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input9 : Chunk := ⟨3,
      wordBlock 12 60 0x8d18d58d6a62b1eca50d916c1b22053223813b240644e54256c6958018058068918958968c48d98dd8dea4eadeae5b22c91d2e0f530667268e791accd620dd0de20640140544264e6916967b2ad9c95caed16d22d6c201addc96 ++
      wordBlock 12 16 0x2258118ccd1e15923542e44654c81981d81e8818858868c2⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h9 : TetraIrreducible1Modes.m400.check models[0]! input9=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input10 : Chunk := ⟨7,
      wordBlock 12 60 0x3843a554154b65667568c7958c28d6a62aceb0bb1eca5cabd11d633223233b544c44e56b64c6956b37b58918958dea4ea5dadeb22c91d23d2ed6b306445672883b19cac0de16b1b530144264e68b691884a4ca65b23c95d16d22 ++
      wordBlock 12 23 0x33346e89d2813113194725026ab74b84488c8aca75ba5cd6d1e0ee0f215917319d1ac⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h10 : TetraIrreducible1Modes.m400.check models[0]! input10=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input11 : Chunk := ⟨8,
      wordBlock 12 60 0x8d6aceb0bca5d11d630d916c1b22053233813b240654256b56c6956b38018058068918958968c48d98dd8deadeae5c91d23d6b0f568e791883accb19d620dd0de16b20630140140568b6916967b2ad9b23c95caed6c201addc96 ++
      wordBlock 12 12 0x1731ac2353a242e54b54c81981d81e8d18d5⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h11 : TetraIrreducible1Modes.m400.check models[0]! input11=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input12 : Chunk := ⟨10,
      wordBlock 12 60 0x16c1b22033223233253b23b33b544b44c44e56b56c56e64c6b378b7b5891a4eb22c91d23d56d6b15e1ab883a63b19d1516b16e1b31b520420630140564e67368b6917b2802803a4ba4cb1db23d22d25d6c40264b7b3804b25d6e ++
      wordBlock 12 10 0x42b42e44665679581d81ecabd11d63⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h12 : TetraIrreducible1Modes.m400.check models[0]! input12=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input13 : Chunk := ⟨14,
      wordBlock 12 60 0x42b54c54e67468d78a81e8d18d5a66ae1b1aca9d13d542213223233b540a44c44e56b64c6536957b58148918958dea4eadeb0db22c91ca6d23d6b0f515e1ab23442968e81aa63d150de16b1b564e691793a4cacdb23c95d22d66 ++
      wordBlock 12 28 0xcd16619321e4356667a282bad1b13c8dd4c33546b89e22941a7ab834ad5af5b15c8ed4ed5e2353a23a3⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h13 : TetraIrreducible1Modes.m400.check models[0]! input13=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input14 : Chunk := ⟨15,
      wordBlock 12 60 0xb1eca8d10d543223b556b6486536906946957b07b47b58148958dea48ad8adaadeb20b22b26c90d20d6b15e2343a08d0a630de0f016b1a81b53203263b03b444844d64a64e8908d88daa4cc94c95d22d660d81b044a894a4dd26 ++
      wordBlock 12 9 0x54e68c68d81e898acaaceb18b1a⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h14 : TetraIrreducible1Modes.m400.check models[0]! input14=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input15 : Chunk := ⟨17,
      wordBlock 12 60 0xa66b18b1ab1eca9d10d540e81691b422132244e6486957b48918958dea48a4aa4ead8adaadeb20b22b26c91ca6d20d690f542968e7918d0accd620de0f03203263a13b444854a56964a64e6918d48d88daacdc95d220d844ad26 ++
      wordBlock 12 21 0x128d5a19a815d2855a994d1e15a2353303a246854c67068d79481e8d5a60a62⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h15 : TetraIrreducible1Modes.m400.check models[0]! input15=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input16 : Chunk := ⟨21,
      wordBlock 12 60 0xd13d61d633b556b6486907b07b47b58dea48ad8adaadeb20c90d20d68d69d6b3a05488d00de0f015816b1a81b53203263b03b444844d56856964a64e6918908938d88daa4cb21b23c94c95d220d81681b032144a693894a4dd26 ++
      wordBlock 12 9 0x31e4758ab68da66b1eca9cabd11⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h16 : TetraIrreducible1Modes.m400.check models[0]! input16=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input17 : Chunk := ⟨22,
      wordBlock 12 60 0xca8ca9cabd10d11d13d60d610da1691701b422132356b6907b48918deadaadeb20c90c91c93ca6d20d21d23d68d69d6b0f542954868e791accd620de15816b3203a13b454a5685696918908938d48daacdb21b23c95168321693 ++
      wordBlock 12 23 0x7a98888ab40e6b51183914ca1a922623533040d68868d78a79481e8988d18d5ae1b18⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h17 : TetraIrreducible1Modes.m400.check models[0]! input17=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input18 : Chunk := ⟨24,
      wordBlock 12 60 0xb1aca8ca9cabd10d13d54d60d631703233b540a44c44e56b64c6536907b5814891a4eb0db20c90c91c93d20d21d23d68d69d6b15e1ab23454881aa63d1515816b1b532056856964e691793890893a4cb21b23d22d66168321693 ++
      wordBlock 12 21 0xa7419a6b01607ab834c663303a23a340d42b54e67468878a81381e898a66b18⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h18 : TetraIrreducible1Modes.m400.check models[0]! input18=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input19 : Chunk := ⟨0,
      wordBlock 12 60 0x992a63a89aceba4c64cd2d15d6328834c4d15107598609a2baccf20d614b1a53103943ac4605595617a27aa8888ca8f2ad1af1d4cd5c2ce5959630ce1631950f615b1ad23642d67681bb1bcad3a45496897928d2a64ac9d12d64 ++
      wordBlock 12 60 0xa76b10c88d1b34e4d59a33123923954645635647a48898c98cead2d490760ad0f10f211b15915c1aa1ac2f63a03a23a554854b54c5ad6366726887948d08d18d695ba1ba60acaaccb19c2dcacd10d61d623644c968e712749795 ++
      wordBlock 12 13 0x28c51186221c3ad43155b6606ad82a8328ad8f6⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h19 : TetraIrreducible1Modes.m419.check models[0]! input19=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input20 : Chunk := ⟨0,
      wordBlock 12 60 0x4d14d551559575e9639a29a3a2ba6bbabc35cf5d350ce0d614b14e1631661931951a31a521c21e4314356667a27aa82a82bad1af1b13c8dd4cd5c0f50f615b15e1ab1ad23642d67668968e79281ba63a64ac9b1bcadd12d15d64 ++
      wordBlock 12 4 0xa5cc64d2d2ce⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h20 : TetraIrreducible1Modes.m446.check models[0]! input20=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input21 : Chunk := ⟨1,
      wordBlock 12 60 0x95baceb1eba4ca4d2ad6328c34c34e38c45559561e71e75e8238628638e2963a2ba6bc75cb50ce0d614b14e1631661951a521c21e31631e46547566266682bc8cc8dd4cd5c0f615b15e1ad2363a467681b8d2a63a64cadd12d64 ++
      wordBlock 12 9 0xd5b54b54c63668c68d74e795813⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h21 : TetraIrreducible1Modes.m446.check models[0]! input21=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input22 : Chunk := ⟨3,
      wordBlock 12 60 0xba4c62ca5d2a28e2ce30e34c38c4114154d559161e65e69e71e8628e29629a2c35cb5cf50cd0ce0d50d621e31631e4314356626667a27aaad1af1c8dd4cd5c0f50f62363a442d54967668968e7917928d2ac9acccadd12d62d64 ++
      wordBlock 12 19 0x8319aab910760ed11e1aa2262354cd74981e8d1992a62a66a89ae4b1e⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h22 : TetraIrreducible1Modes.m446.check models[0]! input22=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input23 : Chunk := ⟨7,
      wordBlock 12 60 0x74979589b95ba5caceb09ba4ca4cd2d2ad6328c2ce30e38c45551155159565e71e8628a38e2963aabb2bc75cb50ce0d614b1631951a531631e46547566266688b8abb11b13c8cc8d0f615b1ad3a45496766898d2a64b1bcadd12 ++
      wordBlock 12 8 0x7adaf6b31d5b33646d5ad6b1⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h23 : TetraIrreducible1Modes.m446.check models[0]! input23=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input24 : Chunk := ⟨8,
      wordBlock 12 60 0xd1320e28e2ce34c4114154d551159161e69e8a38e29629639a2aabb2bc35cb5cf50cd0ce0d50d614b16321e4314357a27aa88b8abad1af1b11b13c8dd4cd5c0f50f615b2363a442d54968968e7917928d2ac9accb1bcadd62d64 ++
      wordBlock 12 11 0x4cd71189b8d1992ae4b09b0bba4ca5d11⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h24 : TetraIrreducible1Modes.m446.check models[0]! input24=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input25 : Chunk := ⟨10,
      wordBlock 12 60 0xc64cabd6320c41559561e65e75e8228638a39639a29a3a2ba6baabbabc35d3514b14e1631661931951a31a521c21e4356667a27aa82a82b88b8abb11b13d4cd5c15b15e1ab1ad23642d54967668979281ba63a64b1bd12d15d64 ++
      wordBlock 12 15 0x315664c891763a340d5ad6b1993a1ca5ca8bb09b0bba3⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h25 : TetraIrreducible1Modes.m446.check models[0]! input25=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input26 : Chunk := ⟨14,
      wordBlock 12 60 0x95b992a5cba3c64cd5d2d20c28e2ce34c34e4d551559561e69e75e8238639639a3a2ca6cc32d320ce0d50d614b14e1631661951a31a521c21e22c666832d4cd5c0f615b15e1ad23642d67668e79281ba63a64b1bcadd12d15d64 ++
      wordBlock 12 1 0x5ad⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h26 : TetraIrreducible1Modes.m446.check models[0]! input26=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input27 : Chunk := ⟨15,
      wordBlock 12 60 0x71e75e8238e09a0a2ca6caacbacc72d320ce0d614b14e1631661951a521c21e22c31031631e3903943a83ac4604654706668888a88c88ca8f08f2c8cd4cd5c0f615b15e1ad2363a03a467267681b8d08d2a63a64caccadd12d64 ++
      wordBlock 12 5 0xa1bb1e34c510595⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h27 : TetraIrreducible1Modes.m446.check models[0]! input27=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input28 : Chunk := ⟨16,
      wordBlock 12 60 0x8d6a5ca60a8caceba4d10d6320e30834838c4d551055059059561e69e8608a39639a0a6caacbac0ce0d50d614b1631951a521e3103903943a83ac46046547056088888b8a8c8c0f615b1ad2363a03a442d54868ea64b1bcaccad ++
      wordBlock 12 4 0x67079479581e⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h28 : TetraIrreducible1Modes.m446.check models[0]! input28=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input29 : Chunk := ⟨17,
      wordBlock 12 60 0xa66ac8b1ec2dca5d1028e2ce30834c38c4504d551061e65e69e71e8608e0aecbacc72cf2d32d720ce0d50d621e31031631e3943ac4604706668c88ca8f08f2ad4d4ad4cd5c0f62363a442d67267668e7928d08d2acccadd12d64 ++
      wordBlock 12 17 0xb0a83688ea72af0af2b120762f03644686b674a78a81e992a60⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h29 : TetraIrreducible1Modes.m446.check models[0]! input29=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

theorem span394 : TetraIrreducible1Modes.m394.Ranked models[0]! TetraPrefixes.p12 27 34 :=
  (((ModeRow.Ranked.leaf (j:=27) (ids:=TetraPrefixes.p12) input0 (by decide +kernel) h0).append ((ModeRow.Ranked.leaf (j:=28) (ids:=TetraPrefixes.p12) input1 (by decide +kernel) h1).append (ModeRow.Ranked.leaf (j:=29) (ids:=TetraPrefixes.p12) input2 (by decide +kernel) h2))).append (((ModeRow.Ranked.leaf (j:=30) (ids:=TetraPrefixes.p12) input3 (by decide +kernel) h3).append (ModeRow.Ranked.leaf (j:=31) (ids:=TetraPrefixes.p12) input4 (by decide +kernel) h4)).append ((ModeRow.Ranked.leaf (j:=32) (ids:=TetraPrefixes.p12) input5 (by decide +kernel) h5).append (ModeRow.Ranked.leaf (j:=33) (ids:=TetraPrefixes.p12) input6 (by decide +kernel) h6))))

theorem span400 : TetraIrreducible1Modes.m400.Ranked models[0]! TetraPrefixes.p11 0 12 :=
  ((((ModeRow.Ranked.leaf (j:=0) (ids:=TetraPrefixes.p11) input7 (by decide +kernel) h7).append ((ModeRow.Ranked.leaf (j:=1) (ids:=TetraPrefixes.p11) input8 (by decide +kernel) h8).append (ModeRow.Ranked.leaf (j:=2) (ids:=TetraPrefixes.p11) input9 (by decide +kernel) h9))).append ((ModeRow.Ranked.leaf (j:=3) (ids:=TetraPrefixes.p11) input10 (by decide +kernel) h10).append ((ModeRow.Ranked.leaf (j:=4) (ids:=TetraPrefixes.p11) input11 (by decide +kernel) h11).append (ModeRow.Ranked.leaf (j:=5) (ids:=TetraPrefixes.p11) input12 (by decide +kernel) h12)))).append (((ModeRow.Ranked.leaf (j:=6) (ids:=TetraPrefixes.p11) input13 (by decide +kernel) h13).append ((ModeRow.Ranked.leaf (j:=7) (ids:=TetraPrefixes.p11) input14 (by decide +kernel) h14).append (ModeRow.Ranked.leaf (j:=8) (ids:=TetraPrefixes.p11) input15 (by decide +kernel) h15))).append ((ModeRow.Ranked.leaf (j:=9) (ids:=TetraPrefixes.p11) input16 (by decide +kernel) h16).append ((ModeRow.Ranked.leaf (j:=10) (ids:=TetraPrefixes.p11) input17 (by decide +kernel) h17).append (ModeRow.Ranked.leaf (j:=11) (ids:=TetraPrefixes.p11) input18 (by decide +kernel) h18)))))

theorem span419 : TetraIrreducible1Modes.m419.Ranked models[0]! TetraPrefixes.p0 0 1 :=
  (ModeRow.Ranked.leaf (j:=0) (ids:=TetraPrefixes.p0) input19 (by decide +kernel) h19)

theorem span446 : TetraIrreducible1Modes.m446.Ranked models[0]! TetraPrefixes.p21 0 10 :=
  ((((ModeRow.Ranked.leaf (j:=0) (ids:=TetraPrefixes.p21) input20 (by decide +kernel) h20).append (ModeRow.Ranked.leaf (j:=1) (ids:=TetraPrefixes.p21) input21 (by decide +kernel) h21)).append ((ModeRow.Ranked.leaf (j:=2) (ids:=TetraPrefixes.p21) input22 (by decide +kernel) h22).append ((ModeRow.Ranked.leaf (j:=3) (ids:=TetraPrefixes.p21) input23 (by decide +kernel) h23).append (ModeRow.Ranked.leaf (j:=4) (ids:=TetraPrefixes.p21) input24 (by decide +kernel) h24)))).append (((ModeRow.Ranked.leaf (j:=5) (ids:=TetraPrefixes.p21) input25 (by decide +kernel) h25).append (ModeRow.Ranked.leaf (j:=6) (ids:=TetraPrefixes.p21) input26 (by decide +kernel) h26)).append ((ModeRow.Ranked.leaf (j:=7) (ids:=TetraPrefixes.p21) input27 (by decide +kernel) h27).append ((ModeRow.Ranked.leaf (j:=8) (ids:=TetraPrefixes.p21) input28 (by decide +kernel) h28).append (ModeRow.Ranked.leaf (j:=9) (ids:=TetraPrefixes.p21) input29 (by decide +kernel) h29)))))


end Seven.GateBits.TetraIrreducible1Rows6
