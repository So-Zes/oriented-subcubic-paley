module

public import Draft.Core.GateRowsData.Suffix311111
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.BetaIrreducible18Modes
public import Draft.Core.GateRowsData.BetaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.BetaIrreducible18Rows14

def input0 : Chunk := ⟨216,
      wordBlock 18 60 0x558c956d155d2557915606d58335640d5c44573515d945807566ca5a10169025a5296c1d5b0b5b8806e409d03374911d90376649da4476991da8476e4ddba377651e1ad78911e44579235e8407a469e95a7ad32b440ad416b5a9af196bd12b444ed11bb4912d440b5b46e48db9326e51db9b2ae902bb4093c2a59d29bba17664edcd4b8476e445 ++
      wordBlock 18 41 0x13af1ad1c2b4754db4536f15686d5a335a86d6ccc6c1d5b4406d115b4856d685db1b78e91e5ad7a6aab075ac2b6b4adadbc6b702adc4abda5b51c2d712b644ae7024d8a936324dd85382a4e10139024ed853c654f6a95033549115274⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : BetaIrreducible18Modes.m3268.check models[3]! input0=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input1 : Chunk := ⟨217,
      wordBlock 18 60 0x5644d5c445990966ca59d2568405a409691a5a5616c455b191b0666c919b4816e201ba816ed85bba474a11d4817644dd990769d1da8476a2ddb9476e91dd9478235e1ad78911e4457a101e91a7aa2eb066ac3dab266ad102b4a9ae40abc42af196bd12b43dad113b4912d711b640edd94b846ee48db9322e6caba40aec45bb3496842ad406e445 ++
      wordBlock 18 52 0x75525e5494db3936d64dc193cd255b595a44569d15b5b573496a445a9916cd25b6b5b4406d115b5ad6e6a1d4407656ddb1b76d2ddb5b76d8de1a5796b5e9907ad2deb597b6b2b2f6adc1ab716af696d0d6b59cad676b5c5ae489b9c0aeda5bb6b536664d9d937494e4093b614f195524455d255840⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : BetaIrreducible18Modes.m3268.check models[3]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input2 : Chunk := ⟨218,
      wordBlock 18 60 0x4ed853c2d4f6a956d155c4557495644d595b573515d6457651601d59b29694a5a5616c1d5b0b56d4a6ca19b4816d2a5b5a96e201b9926f689d91376649da8b76e51dba477651e01d79215e8807a20deb5cac0bab0aeac3dab4a9ad402b5a9af68ad0f6b444ed11bb5c46d903b8336e11bb9216e48db9325563159d29bba17620eb501b7352e4cd ++
      wordBlock 18 59 0x1b560b5a193a316f215d54975685e548ada1930364db493900540d956d6568655a315757166d25a40169035ab316ccd5b6a9b0366d685d03674a19d4897656ddb1b76d2ddb5c7a561e9aa7ac65eb4b7ad6deda4aca1ab4a8adbdab711ae34ad0d6b4b52d489b634ae0adb9076e42db9226e8caba34aecadbb692edaabb6b1362e4d8d9374a⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : BetaIrreducible18Modes.m3268.check models[3]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input3 : Chunk := ⟨219,
      wordBlock 18 60 0x4f0b55632559d956d155d2557915606d58335640d5cd4575915d945990966ca5a101694a5b0756c2d5b1096d4c5b591b0666c6b5b2466e6a9d03376101d9037644dd99276e4de1ad7a069e95a7ad31eba4ac19ab266ad416b902af44abda2b41dad11bb5102d4c9b744ae4c8b9326e51db9b2ae902bb10aecca59d29bba17664de842b8476e505 ++
      wordBlock 18 37 0x13af16d41537065686d5a3356d716acc6ce91b4406d685bda575101da1b76d71e3a4796b5e9aaad182b6f6adc1ab712adc5abd05af696d306b51c2d672b5c4ad716b9c09362a4d91936664d9d937614e4093b61⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : BetaIrreducible18Modes.m3268.check models[3]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input4 : Chunk := ⟨220,
      wordBlock 18 60 0x559d957495606d58735640d595b57111601d5891168435a4096a1c5b0756c2d5b1116c645b5316d5c6c6b5b2466d205b8806e649ba816ed85bda2740cdd19375205d99276a25da8b76e4ddba37a069e8837a911ea64ac19ab246ac99ab4a9ad402b902af0aabc64b446ed244b5c46d913b744ae01dba40aed025a069d8437664ed073b5406e505 ++
      wordBlock 18 50 0x5a90d6a636d695e549ac696d646b82ad5646568715a44569cd5c1c598a9682a5a86d6a445b6b5b1a56f695da1c76d31e0ab796b5e9587a56deb4bad99ab676adc06b711af696d300b5226d676b90b6e488b9226e5adb9c09362e4d8d936664d9d937664e4093b614f0b53c64548d15632⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : BetaIrreducible18Modes.m3268.check models[3]! input4=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input5 : Chunk := ⟨221,
      wordBlock 18 60 0x5735166ca5a06d68405a10d694a5ad316c1c5b0b16c455b191b02e6c199b2466e201b9926e991d03374911d88076641d99276911da7376e51dd94782b5e24479115e48579235e8437a569ea647ad32b02eac19ab246ac99ab440ad326b5a9af192bc65af68ad244b49d2d440b5b46e244b9236e4c9bb116ec6559d29bba17610ed073b7352e445 ++
      wordBlock 18 55 0x13af1b59996a43b59193cd2568715a73575716a1b6c695b4406d115b4856d685d01b7606dd95b76871dc8478695e8887a6aab0adad2b6b666ad9dab6f1ae34abda5b406ed676b634ae065b82b6e465b96b6eda5bb6b533664d8d936464dd993b614f1953daa548d15244558d9567655b4557495606d58335656d5c44⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : BetaIrreducible18Modes.m3268.check models[3]! input5=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input6 : Chunk := ⟨222,
      wordBlock 18 60 0x4f689527455b45581b5644d5c445807562445a4096c1a5b0b5b1ad6ca19b8406ea25bba46f689d0337464dd24474a11d84076649da4476a11da8976e4de1ad79115e8407a911ea64ac0bab0aead102b445ad326b505ae40abc65af68ad0f6b444ed11bb4912d440b640edd12b8336e48db9476e902bb116eccd4f0a9681a7664ee11db9116e505 ++
      wordBlock 18 40 0x5ac0db475b5a193a31751c1e5a5ada19323655b595a1b568cd5a44569d1662a5a86d6a645b3356cd56c695b3a06d115b5ad796b5e9aa7ae8eb075ad3c6b5a8adbdab712af696d489b5b5ad712b9226e7024d8b936364f1913c65⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : BetaIrreducible18Modes.m3268.check models[3]! input6=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input7 : Chunk := ⟨223,
      wordBlock 18 60 0x560cd5c445807562445990969025a4696c1c5b0756c2c5b0b56c425b1896c646c199b0766c919b2866d205b4a96e991d033761cdda7476a25e01d78235e0ad79215e8407a469ea64ac19ab0f6ac91ab266acc1ab481ad2a6b902af40abd12b5326d500b5b46dd12b9216e48db9326e6caba40aec42bb32938424f18958436e109d8437a10ae4cd ++
      wordBlock 18 51 0x1e4604e8c5682b6d181d4707852ebc85b5a0556d655c595910568715a73569d15cd2574496ccd6d101d28675101d95b76871db4c76d71e4407a56deb4bad99ab706b435ad11eb4c1ad672b59dad6d6b5c4ad716b6442e0d5b9226e7024cd99362e4d8d936464d999374e4f0b5524455b45581b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : BetaIrreducible18Modes.m3268.check models[3]! input7=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

theorem span3268 : BetaIrreducible18Modes.m3268.Ranked models[3]! BetaPrefixes.p331 80 88 :=
  ((((ModeRow.Ranked.leaf (j:=80) (ids:=BetaPrefixes.p331) input0 (by decide +kernel) h0).append (ModeRow.Ranked.leaf (j:=81) (ids:=BetaPrefixes.p331) input1 (by decide +kernel) h1)).append ((ModeRow.Ranked.leaf (j:=82) (ids:=BetaPrefixes.p331) input2 (by decide +kernel) h2).append (ModeRow.Ranked.leaf (j:=83) (ids:=BetaPrefixes.p331) input3 (by decide +kernel) h3))).append (((ModeRow.Ranked.leaf (j:=84) (ids:=BetaPrefixes.p331) input4 (by decide +kernel) h4).append (ModeRow.Ranked.leaf (j:=85) (ids:=BetaPrefixes.p331) input5 (by decide +kernel) h5)).append ((ModeRow.Ranked.leaf (j:=86) (ids:=BetaPrefixes.p331) input6 (by decide +kernel) h6).append (ModeRow.Ranked.leaf (j:=87) (ids:=BetaPrefixes.p331) input7 (by decide +kernel) h7))))


end Seven.GateBits.BetaIrreducible18Rows14
