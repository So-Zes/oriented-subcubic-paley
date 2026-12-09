module

public import Draft.Core.GateRowsData.Suffix311111
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.BetaIrreducible10Modes
public import Draft.Core.GateRowsData.BetaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.BetaIrreducible10Rows38

def input0 : Chunk := ⟨244,
      wordBlock 18 60 0x16648624418d7063a51923465ad1a30868ca1a408695b1a60869921a66a32808ca163a818ea263aa18eb863ae28ed863ba28f2063ca18f2a23cd18f34a3d6194912527496a065ac996bc65d949887662449b0766c2d9b2366cadac3cab500af182bca9af4aad11bb5102d474b7152dd94b832ae48dbb328654c98a166acab5112dcd1b744ee11a ++
      wordBlock 18 50 0xac2d4539c8cad6d45c0e3c839851646c69431a52e32258c8d63a648eb063af18f0963da594e525b5c96d865c239758e6ac29ae726c9dad0b6b485af306bda5b51c2dc60b9036e41dbb4aaedad0ce9438c20e6485244149d0538414e5053a41511055441553059031644c59431654c595b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : BetaIrreducible10Modes.m1092.check models[3]! input0=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input1 : Chunk := ⟨245,
      wordBlock 18 60 0x1656c634418d70638518e94644419324654b1957065851963465ad1a30868d21a408691a1a56c69928c89a32368c91a32808ca1632e68ce8a3aa18eb863b618f0b63cad948da5244949d25a1b96a065a8997652621d98b0a6a899b0b66c8d9b2b6b481ad2a6b4c1ad326b500af182bc64b51d2d481b5326dc54b7442dd94b9234654c98a16d444 ++
      wordBlock 18 45 0x539c9b63432761646c65431a50e32648f096539496d6e5d649aa666c9d9b6926dacad3c6b528af696dc50b9036ec54bb236eda50cbd833a50d58435ad0e11838d60e50439920e6a852f614d90537414e505444153c455441561058d61640c59131650c5953⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : BetaIrreducible10Modes.m1092.check models[3]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input2 : Chunk := ⟨246,
      wordBlock 18 60 0x1630458f11640c59131650c59531656c648d1932465491952c65851963465ad8ea063a898ea863ae28ed863c818f34a3cea8f68a3daa9686e5a3396a265ac9976526a1b9aa266b5c9b34ab02eac19ab06eac1dab0f6ad19ab481ad2a6b4c6ad33ab500af386bd12b41dad440b511adc54b7192dd94b8076e48dbb192eccabb44858d19ab2ad503 ++
      wordBlock 18 60 0xe5c65c99ac2c6d05e0e3c4390015118591b165cc64ad1a20069031a50e3a648ea823af18ebca5a139688e5a7496a665b5c975525d649a9926ac29ad2e6b5b9ae726ba29ae926cc29b5926daa9b6b2b0e6af286d489b533ae02db82b6e40db9226e4adb9422ece2bb3aaed0abb6b034460d3b835610d6b438c10e50454f11550c55491552c5881 ++
      wordBlock 18 1 0x3571⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : BetaIrreducible10Modes.m1092.check models[3]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input3 : Chunk := ⟨247,
      wordBlock 18 60 0x14bd858d61640c59131650c59531656c599218e8868c21a328691a1a56c69821a656322e8c8da32808cbda3a818ea863ac98eb2a3ae28ed863ba28f2063ca18f3463d61948da5a8996bc65c1397652628098b0a6a899ad326b5c9b0b66c859b2366cadac3aab0f2ac4aabce1af44ad11bb7112dc54b7192dd94b832aec44bb32adcd1b744ee11a ++
      wordBlock 18 57 0x2b0b596972dd840c9d8398514918584016118591b18e6868401a50c69ad8e9923c259491a52d6969125a7496d725b64975525d649ab0a6b8a9ae6a6b9c9ae926c0d9b2766da5ac0b6bc81af696d01bb44cadc81b80b6e08db8276e0adb84aae1adbb216ec8dbb2b432460c99832c60cb9832f60cea838460e31838d60e60839aa⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : BetaIrreducible10Modes.m1092.check models[3]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input4 : Chunk := ⟨248,
      wordBlock 18 60 0x1552c58811640c59131650c59531656c624418d9065491952c68851a30868ca1a408691a1a61469951a67632268c8da32468c99a32e68e89a3a668ea063b618f0b63cd28f3aa3daa9491252749686e5ad196bc662449a86e6a899ad326c2d9b2166c8d9b2b66ccaac19ab076ad206b4c1ad402d11bb5206d4c9b832ae440948ced074b540edd13 ++
      wordBlock 18 43 0x539c1a50c69ad94e525a4496a665ad696e525d639ad6e6ba49b2766d95ac192b460af696d05cb435ad194b546ee02db8192e0adbb236ecadbb30832460cb9832f60d3a435410d58438c10e34439820e648524414bd8536414dd0538414e5054f1⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : BetaIrreducible10Modes.m1092.check models[3]! input4=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input5 : Chunk := ⟨249,
      wordBlock 18 60 0x18e94644419214648d19510658519630658d196b065ad8c8da32468c99a32808ca163a268ea063a898eb8a3ae68f34a3ce28f5865244949d25a1b96a065a8996bc65d94989126a1b9aa266c1d9b0b66c8d9b2b6b02eac19ab076ac3bab0f6ad102bc60af192bca9af346bce1b43dad11bb7442dd12b7652e05cb9236ed02bb46a62859ab2ad444 ++
      wordBlock 18 52 0x14e725d5cb5172e12b14d70557418c00630318d0c639518e74659d94b5a539496ac65b5c975526ac29ad6e6c9d9b30ab064ac33ab485b4172d0d6b8192e40db90b6ed2a0c91832660cb1832f60ce9435ad1491052f614c0c534314d8c537314e10539415510554c15610624418d10636418e1463a4⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : BetaIrreducible10Modes.m1092.check models[3]! input5=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input6 : Chunk := ⟨250,
      wordBlock 18 60 0x14e5054441530454c9153c455441552458d21640c59431654c595b18910635c18e9464441923464c9196b468c21a40869851a67632858f2a23cad8f34a3ce28f6aa527494a025c1397652621d989126c2d9b2366cad9b32ab066ac1bab076ac2a6b466ad206b4c6ad33abc64af40ad033b41dad11bb7152dd94b832ae48d98a16d444b744ee11a ++
      wordBlock 18 43 0x357114e7232b5b517034f60e3c8398514d70591b18e7469431a52e32358c9923c258f696538494e525c239758e6c9d9b532b0e6af696d01bb9036e41dbb236ece2bb4a833a50d11834c60d33835410d52435610d6b438d20e6083992149105374⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : BetaIrreducible10Modes.m1092.check models[3]! input6=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input7 : Chunk := ⟨251,
      wordBlock 18 60 0x1491052f214bd8530314d10537314e105394153c4554116358599218c0863a21923464c919614658d196b468c21a34869021a66a32268c8ba32368ca0232c68cb8a32e68e89a3a668eb3a3ae69491252809686e62809ad32b02eac1bab076ac2a6b0e9ad19ab481ad306b4ceb4346d113b446ed446b5206d4c1b5326e05cb846ee48dad11ad074 ++
      wordBlock 18 60 0x94a62d45e14e7068ea8ce4a5b84b84ac32760d3d8358514d70584016118634318e5064ad1a10069aa8ceaa3a6494ac253949684e5ad696d925b9496e92638298e8a6a0b9a9926b4b9ad6e6b649ae726ba4ac346d05cb435ae02db8672e1adb9036e42db9226e4ad0c99832e60cbd833020cd9033aa0d20434ee0d52435ad0e11838c60e3583982 ++
      wordBlock 18 1 0x585e⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : BetaIrreducible10Modes.m1092.check models[3]! input7=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

theorem span1092 : BetaIrreducible10Modes.m1092.Ranked models[3]! BetaPrefixes.p331 94 102 :=
  ((((ModeRow.Ranked.leaf (j:=94) (ids:=BetaPrefixes.p331) input0 (by decide +kernel) h0).append (ModeRow.Ranked.leaf (j:=95) (ids:=BetaPrefixes.p331) input1 (by decide +kernel) h1)).append ((ModeRow.Ranked.leaf (j:=96) (ids:=BetaPrefixes.p331) input2 (by decide +kernel) h2).append (ModeRow.Ranked.leaf (j:=97) (ids:=BetaPrefixes.p331) input3 (by decide +kernel) h3))).append (((ModeRow.Ranked.leaf (j:=98) (ids:=BetaPrefixes.p331) input4 (by decide +kernel) h4).append (ModeRow.Ranked.leaf (j:=99) (ids:=BetaPrefixes.p331) input5 (by decide +kernel) h5)).append ((ModeRow.Ranked.leaf (j:=100) (ids:=BetaPrefixes.p331) input6 (by decide +kernel) h6).append (ModeRow.Ranked.leaf (j:=101) (ids:=BetaPrefixes.p331) input7 (by decide +kernel) h7))))


end Seven.GateBits.BetaIrreducible10Rows38
