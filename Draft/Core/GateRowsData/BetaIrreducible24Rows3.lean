module

public import Draft.Core.GateRowsData.Suffix211111
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.BetaIrreducible24Modes
public import Draft.Core.GateRowsData.BetaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.BetaIrreducible24Rows3

def input0 : Chunk := ⟨8,
      wordBlock 18 60 0x1152045491152c45a8116b448d21256c499284a021a1b868721a1e872a21cad8734a1cd4876522235888da226088a0222f68a86e2ac98ad862da5908ce4236909c24a8892a264a8b92b264aca92d2e4c2ac407b102ec42b710aec446f111ec456f1280c5c431712c5c5b201dc80d7211dc85672260c9a274033d02af4280d1a234689d1d27474a ++
      wordBlock 18 41 0x291d04d8013661133a1daa8a8722a888b5922da49364b102bc499b2264c9a37468dd1d3814a8056a015ad0634018d20635819100646019900664822f008bd8236408e9023a50932429180a56029590a56c427010bc042f21132044c9⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : BetaIrreducible24Modes.m1057.check models[3]! input0=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

def input1 : Chunk := ⟨10,
      wordBlock 18 60 0x296b4a635298d8aa192a86cab182ac6caba12ae90c42b310b4c48831400c5a8316b4c63631e48cb1b32d2d16764606d184046441195b475912635498d927494a06d281d4a46129584b1812c644b1952d614b5912da5518c9463651b294749521014c2d536ab10adc42bb111bc45731280c5b5b211bc84772260c8d832689d00cf4688d1a274749 ++
      wordBlock 18 50 0x523451c624758149905264ca4882a870c4c831bc4ca8932b251c2a471811cd2476a91dad4b58d46315244149135364b111ac49831266c4d831366c89932366c9a374073d03cb4276d0bc342f6d1a374710250b4942e252a095ad25b58971225c589792268709a1e26c609b1b26e90a500⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : BetaIrreducible24Modes.m1057.check models[3]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

def input2 : Chunk := ⟨14,
      wordBlock 18 60 0x35b44d71135e48d79436c6ce42d39234e5ad39b28eb4c3ae9136764dd2538424e4093c2d4f1893d614f5913da255b4557495606d58405644d595b571915d9459b2967495a069681b5a109691a5a5696c2d5b59232368ca0232f68eb263b618f34a3da2948ce523494a1252f69686e5ac99734a5cd498912628098a1262859ab266aca9ad326c2d ++
      wordBlock 18 56 0x3521939059890cbb6659b365d932d214b5052dbc4b6f635c58db5c36e8ce4cd3940ceb4b4dbc5374e4f19556d6561195d635a10d68455a40d69185b0a96dad8ca163ace8f6965246949c25286968725b5b9aa2e6b4b9b3566da59b6a8b4292d204b5002d404b5a92d6b4b6362dc48b7922ed84bba435204d50035404d636⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : BetaIrreducible24Modes.m1057.check models[3]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

def input3 : Chunk := ⟨15,
      wordBlock 18 60 0x571915d645765166ca59d25674a5a069681b5a07568405a409695a5b0b56c645b591b02e6c2a5b1ad6e101b8426e119b8806e205b9926e999ba896ed85bba16ee89bba4741cdd07676101d8817620dd91376649d993786b5e8427a469ea8cac0bab076ac3dab4c9ad406bda2b40ced074b446ed444b5402d501b734adcd4b9112e48db9336e505 ++
      wordBlock 18 54 0x56079b07576219da1c780aeb035ac3d6d01eb447936314dbc53da5559c158465b0a96dac6e215d9917686ddb5b76d71e8437a20dea8b7ad2deb597ae8ab445ad216b505ad6b6bcadb940eeda5bb6aaedad4d8d937494e10938464f0b53c624f1913d614f5893d644f6a95631558d9567655d2558405644d595b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : BetaIrreducible24Modes.m1057.check models[3]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

def input4 : Chunk := ⟨17,
      wordBlock 18 60 0x1532455491634458d21640c595b1664c63a41923464cd19524654c196b4691a1a56869928c8da32468c99a32808eb263b618f0b63ca98f68a5233948da52809686e5a89973465cd497652624498a1262859a86e6a899ab2a6c2d9b2b6b02eac1dab0f6ad206b4a9af18abd12b41dad11bb5112d481b540edcd1b734adcd4b8076e440b9116e505 ++
      wordBlock 18 58 0x196ac63031a20e63a2ac3d6bda1b407ad11eb80aee4430cc1833a50d118348516358654b1a10a32858ce8a3ba18f696524694a1a52f2968725b5b96d725b63975926a889aa2e6cd59b6926daaac3c6b505af196bda5b406ed443b511ae42db9222e503bb2b6eda5bb6aaedac0c99832f60ce8834810d6a435ad0e3483902149d05364⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : BetaIrreducible24Modes.m1057.check models[3]! input4=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

def input5 : Chunk := ⟨21,
      wordBlock 18 60 0x6ee85d033741d1d0767610dd88076205d9927664dda8978075e1ad7a101e8427a201e9927aa31eb4c7ae92b02eac3dab4c9ad406bc62af192bcd2b40ced0f1b446ed440b5112d501b734adcd4b744add13b7652e01db846ee445b9336e500b9416ec64cc2a73280cca1b3364ccd9b5033d446f515bd4a1356d1d5c475712d82b76284d9b2b674a ++
      wordBlock 18 48 0x7ad2ab035af686ec2ad407b56d4d80adb88576119db4b76d6ddb5c7a10de8837aa2deb4b7ad66b445ad416bc65af696d446b940eec2dbb696edaabb6b2edadcca173636cdbc736f6cdc5b5286d4c1b5636d5b5b56f2d8c176688d9b49b1ad6e109b8806e205b9926e999bb61⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : BetaIrreducible24Modes.m1057.check models[3]! input5=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

def input6 : Chunk := ⟨22,
      wordBlock 18 60 0x14e9055491634458d21640c595b1664859931891063a41932464cd19524654c196b469021a56c69928c8da32668eb263b618f2a63cad8f68a5233948d25236949d2528094a125a1b96a265cd497652628098a1262859a86e6a899aa326aca9ab326c2dcc0bb3266cca033302cda273712d446f515bd4c035711d5c4b60add846f6244d9a37674a ++
      wordBlock 18 48 0xd11435058f1973035d407b515ed80af60ab0ce9434460d40458431635859901952c69038ca163ba18f18a3da594a1a5a1c971926a8b9b0aa6c649b6526da29b6966daacca173636cd9db36f1cdbdb5246d4a1b5636d5b5b5716d5d33602d0c99832f60d6a435ad0e34852f6⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : BetaIrreducible24Modes.m1057.check models[3]! input6=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

def input7 : Chunk := ⟨24,
      wordBlock 18 60 0x35204d501358d8d6d135c44d79235e50da1b36c6ce42d39234e50039b28ea1b3ac6ceba44dd2538404e1093c2a4f0b53c624f1913d644f689563655b45581b5610d59135765166ca5a06d68405a569695b5b0b56c645b593302ecc2b73246cc99b3280cca1b3302ccd9b5033d446f515bd49135280d4c0f5689d5b4760add846b615cd891366ca ++
      wordBlock 18 42 0x36878ea8b4e3473305d82acb4852d414b6f635c58db5c3ad2d36f14f19558465634559935a10d69035a5656c2a5b6956daa5b6b73236cca1732f6cd9db5246d4a1b52f4d5b5b6303d9a20b4812d2a4b5012d6a4b6362de48bb612ee84bba4⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : BetaIrreducible24Modes.m1057.check models[3]! input7=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

theorem span1057 : BetaIrreducible24Modes.m1057.Ranked models[3]! BetaPrefixes.p33 4 12 :=
  ((((ModeRow.Ranked.leaf (j:=4) (ids:=BetaPrefixes.p33) input0 (by decide +kernel) h0).append (ModeRow.Ranked.leaf (j:=5) (ids:=BetaPrefixes.p33) input1 (by decide +kernel) h1)).append ((ModeRow.Ranked.leaf (j:=6) (ids:=BetaPrefixes.p33) input2 (by decide +kernel) h2).append (ModeRow.Ranked.leaf (j:=7) (ids:=BetaPrefixes.p33) input3 (by decide +kernel) h3))).append (((ModeRow.Ranked.leaf (j:=8) (ids:=BetaPrefixes.p33) input4 (by decide +kernel) h4).append (ModeRow.Ranked.leaf (j:=9) (ids:=BetaPrefixes.p33) input5 (by decide +kernel) h5)).append ((ModeRow.Ranked.leaf (j:=10) (ids:=BetaPrefixes.p33) input6 (by decide +kernel) h6).append (ModeRow.Ranked.leaf (j:=11) (ids:=BetaPrefixes.p33) input7 (by decide +kernel) h7))))


end Seven.GateBits.BetaIrreducible24Rows3
