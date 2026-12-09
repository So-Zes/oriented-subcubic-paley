module

public import Draft.Core.GateRowsData.Suffix311111
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.BetaIrreducible10Modes
public import Draft.Core.GateRowsData.BetaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.BetaIrreducible10Rows40

def input0 : Chunk := ⟨311,
      wordBlock 18 60 0xe64852f214bd854c11552458d616648630218e88648519614658d196b468c21a32868d21a408691a1a648699a8c89a322e8c8da32468ca0232f68ea063aa18eb263aca8ee8a3c818f3463cd28f38a3ce98f6aa523696a265d949aa266cd2cc5873246cc99b3761d45675171d4c035689d5d53601dd827760add9a27670a8f2a66acad8c0b668d ++
      wordBlock 18 60 0xd417858561a3aa52169487a5a5c96e125b9c975725d84d407b56160d3d854461531854f61610058461644063001a10069aa94b5a5a4496d725c449715263829a9926ac29ae6a6b9c9ae926cea9b64a6d949b6926daacd99b3676d491b5270d58db5644d59535744d80b7660dd9c4367640c99832e60cbd834ee0d50435ad0e11838d60e4083982 ++
      wordBlock 18 1 0x585e⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : BetaIrreducible10Modes.m1092.check models[3]! input0=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input1 : Chunk := ⟨312,
      wordBlock 18 60 0x1550c55491552c58d61640c59131654c595b18e88654b1a21468ca1a408691a1a564695b1a60869851a64a32268c8da32468cbda3a818ea863ac98eb863b618f0b63cad8f34a3cea8f68a3daa9686e5a8196a265ad196bc65c139734a62809aa266c2d9b2366cad9b32b312acc91b3266d444f515bd45cf5300d5c4b601dd823762800ce8b6302 ++
      wordBlock 18 41 0x652bd5858524616118591b18ea869ad8f096524694b5a63a29ad666c25cc44b3636cd99b3676d444b514bd491b5676d5b5b612ad852f67100c99832e60cbd834c10d32435410d58438460e35839020e504398214bd854c9153c45503⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : BetaIrreducible10Modes.m1092.check models[3]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input2 : Chunk := ⟨313,
      wordBlock 18 60 0x1550c554b163c459131650c59531656c624418d70638418e9064c919524654b8c89a322e8c91a32f68e89a3a668ea063aa18eb3a3ba28f2063cd18f34a3ce98f6aa5a1b96a065ac996bc65d94989126a88cc0bb3266cda0736a9cdc0b3761d40cf511bd45735244d49d35313d59d35681d5a2756b1d5d536303d9b2b670a973466acad4c0f674c ++
      wordBlock 18 48 0x194af632b9ae0a6c6cd80af66c2d9ca8591b1940c69031a4606943969125c549a82e6a809ab0a6b8a9b3aa6d949b6ab306ecc1db3264cc9db36b1d43db5654d852f6264d8d8f67640c99832e60cbd834c10d32435490d58438d10e50452f614d90538414e9054c9153c45503⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : BetaIrreducible10Modes.m1092.check models[3]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input3 : Chunk := ⟨314,
      wordBlock 18 60 0x18e94655c1963465ac196b468851a30868ca1a56c69851a67632808ca163a818eb863ae28ed863ba28f0b63ca88f3863ce28f3aa527496b265c139765262449b0766c2d9b2366cad9b34b30adcca033285ccc033689cdc4b3761d40cf511bd44cf515bd45cf5244d4d1356b1d5d275754d8237609dd8d936689d9c0b670ad9c4a3ca998a166aca ++
      wordBlock 18 42 0x96e7332350e614591b8c8d63ac18ebc63c258f3063da5969125c1b9708e5c549ab0a6b9acdd073771d4993602dd8ab767640ce9439020e6485244149d0536414dd0538414e5054441553058d21640c59131654c595b16648624418d9063a4⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : BetaIrreducible10Modes.m1092.check models[3]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input4 : Chunk := ⟨315,
      wordBlock 18 60 0x1511054c9153c4550315510554c1561059031644c59531656c599218e9464441952c6585196b468c21a32868d21a46869591a56e32268ca1632c68cbda33a28ea063ae18ed863ca88f2b652449686e5a3396a065a8996b265d94989126a1b9aa266c2d9b2b73266cca173364d49135274d4a035344d5c43635cd9a2366cad9c28654c98a176302 ++
      wordBlock 18 38 0xd4878539c1a3aa6d8dd585b672a1646c69aa8f0963ca0971526a809b0366d95cd8bb3636cd99b3676cdccb535cd58db5676d5b5b56f60cbd833640ce9434c10d32434e90d58438460e35839020e60839920e6a85394⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : BetaIrreducible10Modes.m1092.check models[3]! input4=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input5 : Chunk := ⟨316,
      wordBlock 18 60 0xd9d1034460d31834ce0d58435ad0e34439411530455031550c554b1630459031644c59531656c648519324654b19614658d196b469591a56e3a818ea863aca8ee8a3c818f3863ce28f6aa5a1b96a265af1972065d949aa226b5ccc0bb3161cda073712cdd273761d42c75159d5c4b5749d5d335754d807760add9a176702d9c2a5cd19ab2b30a9 ++
      wordBlock 18 56 0xd5c63ab1d407b56160d3d835a50e3c454461531854f616100591b165cc65031a40c69181a46e3a648eb063af19682e5a13969125a7496d725c44971525c649a82e6a649ab0a6b9c9b1926cc29b3aa6d949b68a6da49b6ab3066cc1bb3636cd99b3676cda87372acdccb3741d41db50f6d591356d6d5d13602dd98376644⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : BetaIrreducible10Modes.m1092.check models[3]! input5=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input6 : Chunk := ⟨317,
      wordBlock 18 60 0x18e0863a21a21468c21a328691a1a56c69858c89a322e8c8da32468c99a32f68ea063aa18eb263ae18ed863ba28f2063cd28f3863ce28f68a523696a265ac996bc65c139765262809aa266b5c9b0766c2d9b2366cadcc2b7312acc91b3266cda0736a9cdd875113d446f515bd45cf5300d5a2756b1d5d335754d82376689d9c2a3ca99ab2b6302 ++
      wordBlock 18 41 0x25a5c97613561614918591b18ea869ad8f0965246969125c449ab0a6b8a9ae726c64cd9db36b1d491b5644d5953612ad852f6710d9d9032e60cbd833020e11838c60e35839020e608399214bd858d21640c59131654c595b166486302⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : BetaIrreducible10Modes.m1092.check models[3]! input6=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input7 : Chunk := ⟨318,
      wordBlock 18 60 0x1550c554b1644c59531656c599218d7064c91952c68851a30868ca1a408691a1a564695b1a60869858c8da32468c99a32f68e89a3a818ea863ae68ed863c2d8f34a3da28f6aa52449686e5ac996b465c139a86e6a899b0b66c8d9b2b66ccacc2b73246cc99b3364d41d3511bd45735173d49135313d8077608dd89136303d8d1058d1d4c0f611a ++
      wordBlock 18 32 0x194ac39851646c69ad969125ad696e526d95cc0db3076cc9933276d45335154d84ab614b0c99832e60cbd834c10d32435410d52439020e60839920e6a852f614e1054c9153c45503⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : BetaIrreducible10Modes.m1092.check models[3]! input7=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input8 : Chunk := ⟨319,
      wordBlock 18 60 0x196b065ad8c89a32368c91a32668ca0232f68e89a3a668ea063a898eb8a3ae68ed863ba28f0b63c818f3463cd28f3aa5a1b96a265af19765262449a86e6a899b0766c2d9b2366cadcc0bb3246cc99b3364cda073689cdc4b5033d444f511bd45735244d49d35313d4d135674d5d475754d5dd3615bd8c0f66cad9c2b67128f2a662859ab2b6285 ++
      wordBlock 18 44 0xcc150539c15673602b14d70630318e746500196763ac68f6965a13969125ad696d725c549ab0b3076cc3bb3264cda8736b1d45535654d89936363d9d9032f60ce9452f614c0c536314dd0539415110554415530558418910636418e94648d19614658d⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h8 : BetaIrreducible10Modes.m1092.check models[3]! input8=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

theorem span1092 : BetaIrreducible10Modes.m1092.Ranked models[3]! BetaPrefixes.p331 111 120 :=
  ((((ModeRow.Ranked.leaf (j:=111) (ids:=BetaPrefixes.p331) input0 (by decide +kernel) h0).append (ModeRow.Ranked.leaf (j:=112) (ids:=BetaPrefixes.p331) input1 (by decide +kernel) h1)).append ((ModeRow.Ranked.leaf (j:=113) (ids:=BetaPrefixes.p331) input2 (by decide +kernel) h2).append (ModeRow.Ranked.leaf (j:=114) (ids:=BetaPrefixes.p331) input3 (by decide +kernel) h3))).append (((ModeRow.Ranked.leaf (j:=115) (ids:=BetaPrefixes.p331) input4 (by decide +kernel) h4).append (ModeRow.Ranked.leaf (j:=116) (ids:=BetaPrefixes.p331) input5 (by decide +kernel) h5)).append ((ModeRow.Ranked.leaf (j:=117) (ids:=BetaPrefixes.p331) input6 (by decide +kernel) h6).append ((ModeRow.Ranked.leaf (j:=118) (ids:=BetaPrefixes.p331) input7 (by decide +kernel) h7).append (ModeRow.Ranked.leaf (j:=119) (ids:=BetaPrefixes.p331) input8 (by decide +kernel) h8)))))


end Seven.GateBits.BetaIrreducible10Rows40
