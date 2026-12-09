module

public import Draft.Core.GateRowsData.Suffix211111
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.BetaIrreducible18Modes
public import Draft.Core.GateRowsData.BetaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.BetaIrreducible18Rows3

def input0 : Chunk := ⟨8,
      wordBlock 18 60 0x95642561096942918109c042f010bd844c8113244549116a048ca12348494b126aa123684a0212d684bda1a1b870b21cd2873521d94876b222368898222708a8662a1b8aa262c1d8b2b62da5908da4a1b928ce4a8992b264b4b930b64cad9332b102ec42b710aec446f111ec4c0316d6c5c4b201dc80d7215bc9a272749d00cf40abd1a274749 ++
      wordBlock 18 44 0x8aa322acc8b334126604e8024c80952029001244c49901264e1c2a8764a1daa8a8722b5c8b1922c658b6924c8d9364b1266c4d832075c8237408dd0c434676d1bc7474e04b5813a4052a015a8056b41910064601990089c022f608d80236408e9024c9⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : BetaIrreducible18Modes.m1081.check models[3]! input0=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

def input1 : Chunk := ⟨10,
      wordBlock 18 60 0x290d4a50029460a5a5296b4a6f12a86cab192ae84aba4310b4c488312a0c500318d8c792328cccb1b458b9167645b5918404656d1c2c470b51d64476512631499d929584b0752c644b5912da5518c947495206d482b5252d495b536ab111bc447b115bc4c43135cc4d9316d6c82b7211dc856f2260c8c632360c9a2740add052f4270d1a274749 ++
      wordBlock 18 48 0x29320a5484b07148d052640a48829234a51d2a870c6f132b251990470a91cd2474491daa476b52d5c51bc54873524414cd25364b10d6c49831266c4d831366c5b4b208dc89d32276c8d9b4073d044f42f0d0bdb4310d1bc746f62546095a8258b896d625e489b1b29074a42d⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : BetaIrreducible18Modes.m1081.check models[3]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

def input2 : Chunk := ⟨14,
      wordBlock 18 60 0x39074e48d396b4e6ca39c08ea1b3ac6ceb4c3ad70eba44d8b936664d9d937494dd8538404e4093c2a4f1893d624f5913daa559d956d155bc557495606d595b571115d9459b29674959d29681a5a10168425b0b56c445b5716d648c8da32f68eb263b618f0aa3c2d8f34a3da2948d2528094a125a1b96a265cd2973525d9498a0262849b2b66cca ++
      wordBlock 18 55 0xbaf159eaa5d5c2d214b5052d584b5a52dbc4d71636d70db9339ea936f14dd993c655664d5d5c5a10d68ca5a40d694b5a5623af19491a528694b5a52f096d725da49aa2e6ccd9b6966daa2d204b4a92d400b5012d8b8b6362de48bb612ee84bba435204d50035404d63635b44d71135e48da3336c4cdb1b36e50dba4⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : BetaIrreducible18Modes.m1081.check models[3]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

def input3 : Chunk := ⟨15,
      wordBlock 18 60 0x575915d9459b29674959d29681b5a10969025a5696c2d5b1116c645b5716d646c0b9b0766e109b9926e991ba816ee85d033741d9d8437620dd91376911da7476a05da8976e51dba478235e1ad7a409e91a7a649ea447ae92b02eac19ab440ad2a6b4c9ad406bc64af34abda2b40ced11bb5402dc44b744add94b8076e445b9216e48db9336e505 ++
      wordBlock 18 47 0x15716ac1d6d11e4d8a937664f695563255b59b1a57686ddb5c76e4ddba37a10de8837a6a9ea8b7ad2deb5bad116b485ad3c6b505af196bdadb435ae5adbb6a936364d91936664d9d937614e1093c2d4f1893d624f6a9563655b4557495606d58335610158435644d595b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : BetaIrreducible18Modes.m1081.check models[3]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

def input4 : Chunk := ⟨17,
      wordBlock 18 60 0x1664c624418d7063a419214648d1932465ad1a32869021a468695a1a64a322e8c8da32468c99a32808ca1a3a818eb263b618f0b63cad8f34a3da2949d252809686e5a3396a265ad196bc65cd2973525d949891262809a86e6a1c9aa266b4c9b0b66cad9b32a6cd2ac1dab481ad2a6bc62af44abda2b41ced11bb5102dc44b7192dd94b9236e505 ++
      wordBlock 18 56 0xb82ac53061a10c6883b447ae02b0d21452d61620c69031a52c69aa8ee8652409491a528694e525a8496a325b5b96d725b639aa2e6da49b6aab429ad116b4f1ad416bc65af696e42db9322ec62bb336ecd5bb692edaabb6b032460c99832f60d52435610d6b438d20e40852f614d9053941552458d21640c59131656c5992⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : BetaIrreducible18Modes.m1081.check models[3]! input4=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

def input5 : Chunk := ⟨21,
      wordBlock 18 60 0x6ee85bba4740cdd07376101d8437620dd91376649d99376911da7476a05da8976e51e01d78235e1ad7a101e8427a649ea8c7ad31eba4ac0bab076ac3dab4c9ad406bc62af40abd12af68ad4c9b5402dc44b7352e01db846ee445b9326e4cdb9416ec64bb32aed12cc0bb3266cca033286ccc1b3364cdaa73761d456f5300d5a276689d9b2b6702 ++
      wordBlock 18 47 0x1b1a57686dda8476d31db5b76d71db937a10de8837a6a9ea8b7ad2eb445ad3c6b505af196bda5af6b6d0d6bb0b6ec42bb68aeda5bb6aaedadccbdb3636cdb5b36f1cdc073716cdd9b5286d4bd35306d4d7356d6d5bcb56f6d5c5b614bd9b49b1ad6e201b9926ea05bb61⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : BetaIrreducible18Modes.m1081.check models[3]! input5=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

def input6 : Chunk := ⟨22,
      wordBlock 18 60 0x1552458d21640c59131656c59921664c624418d7063a41921464c9193346549196b468ca1a40a32368c91a32668ca1a3ac98f2b63cd28f68a523494912527494a025a1b968ce5a8196b265cd2973525d94989126a1c9aa266a8c9ab326c1d9b0b66c8d9b2b66ccacc0bb3266cda273749cdd875033d444f515bd49135711d8077608dd9c0b674a ++
      wordBlock 18 46 0xd11435051a10c68838f19434f10d404594b1a40c694a1a52c69aa8ebc63ba18f6965286971926a8b9b1926ccd9b3566daaccd833636cd9db368ecdbc75073d452f5306d4d7356d6d5c5b602dd852c32660cbd833a40d52435610d6a435ad0e408524414e5053a4⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : BetaIrreducible18Modes.m1081.check models[3]! input6=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

def input7 : Chunk := ⟨24,
      wordBlock 18 60 0x35c44d7913686cda3336c4cdb1b36e50e41d390b4e48d39400e505396b4e6ca39e48eb1b3ad30eba44d99936764dd8538404e10939024f0a93c2d4f1893daa558c5563655d25581b560cd58405610d595b571115d9459d25674a5a0696c2d5b5316d5c5b59330adcc2bb3246cc99b3280ccd933689d444f515bd49135300d5a27611bd9b2b6702 ++
      wordBlock 18 43 0x330753aa2d6ccdd82acb4852d414b6f14dbc53c65559195cd45a10d68ca5a40d694b5a5616daa5b6b16dadcc8db3264ccbdb3360cdbdb5286d4bd35306d4d7356d62d204b5012d6b4b62e2de48b7a22ed84bba12ee90d48135400d501358d8d6f1⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : BetaIrreducible18Modes.m1081.check models[3]! input7=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

theorem span1081 : BetaIrreducible18Modes.m1081.Ranked models[3]! BetaPrefixes.p33 4 12 :=
  ((((ModeRow.Ranked.leaf (j:=4) (ids:=BetaPrefixes.p33) input0 (by decide +kernel) h0).append (ModeRow.Ranked.leaf (j:=5) (ids:=BetaPrefixes.p33) input1 (by decide +kernel) h1)).append ((ModeRow.Ranked.leaf (j:=6) (ids:=BetaPrefixes.p33) input2 (by decide +kernel) h2).append (ModeRow.Ranked.leaf (j:=7) (ids:=BetaPrefixes.p33) input3 (by decide +kernel) h3))).append (((ModeRow.Ranked.leaf (j:=8) (ids:=BetaPrefixes.p33) input4 (by decide +kernel) h4).append (ModeRow.Ranked.leaf (j:=9) (ids:=BetaPrefixes.p33) input5 (by decide +kernel) h5)).append ((ModeRow.Ranked.leaf (j:=10) (ids:=BetaPrefixes.p33) input6 (by decide +kernel) h6).append (ModeRow.Ranked.leaf (j:=11) (ids:=BetaPrefixes.p33) input7 (by decide +kernel) h7))))


end Seven.GateBits.BetaIrreducible18Rows3
