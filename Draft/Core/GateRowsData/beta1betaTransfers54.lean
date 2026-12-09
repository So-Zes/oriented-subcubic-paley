module

public import Draft.Core.GateRowsData.beta1betaModesPart0
public import Draft.Core.GateRowsData.beta1betaModesPart1
public import Draft.Core.GateRowsData.beta1betaModesPart2
public import Draft.Core.GateRowsData.beta1betaModesPart3
public import Draft.Core.GateRowsData.beta1betaModesPart4
public import Draft.Core.GateTransferReceipt

@[expose] public section

/-! # Rule maps and permuted exception indices on the printed elementary gate -/

namespace Seven.GateSheet.beta1betaTransfers54

open GateBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem row1716 : Transfer.Receipt (stencil GateBits.models[3]! 1230) (stencil GateBits.models[3]! 1716)
    beta1betaModes.m1230.bad beta1betaModes.m1716.bad :=
  ⟨.reverse,⟨[3,2,1,0,5,4],[1,0,2,3,5,4],[1,0,2,3,5,4]⟩,(wordBlock 5 27 0x14830083acd6f8b52329c1ae7b0c752d09).toArray,
    by decide +kernel,by decide +kernel,by decide +kernel⟩

def row1720_addresses : Array Nat := (wordBlock 8 60 0x6268696563716c6f6a6066706461676b6d6e54574e5158525d4f555653505a5b5e5f595c484b4344464a3f4047454c4142494dcecccdc9cacbc7c8c6 ++
      wordBlock 8 60 0xaaa09d9fa5aca2a39b9ea1a6a8aeafab9aa7a9ad888b928d8c94998a8f909893898e91959697738581777c787b82867e76797a7274847d808375877f ++
      wordBlock 8 60 0x292122201f1d1c1e0d0e1b1416101113120f17181a19150a0c08090b0305060407010002b2b7beb0b3b5b6b8bbbfc1c5c3b9bcc0c2b1b4bac4bd9ca4 ++
      wordBlock 8 27 0x343a3b3c3d33393536373830313e322e232f242a2b2d2c25262827).toArray

theorem row1720_length : List.length beta1betaModes.m1260.bad = 207 := by decide +kernel

theorem row1720_window0 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,5,4],[1,0,3,2,5,4]⟩ (stencil GateBits.models[3]! 1260).kinds (stencil GateBits.models[3]! 1720).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1260.bad beta1betaModes.m1720.bad row1720_addresses 0 100 = true := by decide +kernel

theorem row1720_window1 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,5,4],[1,0,3,2,5,4]⟩ (stencil GateBits.models[3]! 1260).kinds (stencil GateBits.models[3]! 1720).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1260.bad beta1betaModes.m1720.bad row1720_addresses 100 100 = true := by decide +kernel

theorem row1720_window2 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,5,4],[1,0,3,2,5,4]⟩ (stencil GateBits.models[3]! 1260).kinds (stencil GateBits.models[3]! 1720).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1260.bad beta1betaModes.m1720.bad row1720_addresses 200 7 = true := by decide +kernel

theorem row1720 : Transfer.Receipt (stencil GateBits.models[3]! 1260) (stencil GateBits.models[3]! 1720)
    beta1betaModes.m1260.bad beta1betaModes.m1720.bad := by
  refine ⟨.reverse,⟨[3,2,1,0,5,4],[1,0,3,2,5,4],[1,0,3,2,5,4]⟩,row1720_addresses,by decide +kernel,by decide +kernel,Transfer.checked_windows ?_⟩
  have h := (Transfer.window_join (Transfer.window_join row1720_window0 row1720_window1) row1720_window2)
  rw [row1720_length]
  exact h

def row1722_addresses : Array Nat := (wordBlock 9 60 0x40a0d0484432150e89441ecf87d3fa00fc7a3b1d4ee783c9d0e672389c0de6e351a4da6c35994cc633219cd05d2f17cc0613146635188dc722b138a45a2f0e8843e2511 ++
      wordBlock 9 60 0x692e172b35a2e96ab75b2ed58a854aa956b056ab95eb258b0d88c25e2f57ebe60b013ca04fa89429d4ca69369c53a8d48a5532311a8e4823d16914924d14964ba612895 ++
      wordBlock 9 60 0x7ebf9ff0080c0a070482c1a0f0885426170c86b59a8d76ab81b0d96f369b6dd6e37dc2e271b91cae7733a1d2ea75bb1daee783bd94c663b2192c56633596ce69b3da0d1 ++
      wordBlock 9 60 0x160ac5a2e1a8d86826118803e22108904a271407032160a8602e1a0d8743c09050341c0001810160c008140c07040081e1008848261478be1e4f67bbcde8f57cbe9f6fc ++
      wordBlock 9 45 0x4f28148a6572c150aa512b164b45b2e1048443221288c4523920924b261349c381b8e8723b1e0f47c3f200c86630178a45431).toArray

theorem row1722_length : List.length beta1betaModes.m1236.bad = 285 := by decide +kernel

theorem row1722_window0 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,3,5,4],[1,0,2,3,5,4]⟩ (stencil GateBits.models[3]! 1236).kinds (stencil GateBits.models[3]! 1722).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1236.bad beta1betaModes.m1722.bad row1722_addresses 0 100 = true := by decide +kernel

theorem row1722_window1 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,3,5,4],[1,0,2,3,5,4]⟩ (stencil GateBits.models[3]! 1236).kinds (stencil GateBits.models[3]! 1722).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1236.bad beta1betaModes.m1722.bad row1722_addresses 100 100 = true := by decide +kernel

theorem row1722_window2 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,3,5,4],[1,0,2,3,5,4]⟩ (stencil GateBits.models[3]! 1236).kinds (stencil GateBits.models[3]! 1722).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1236.bad beta1betaModes.m1722.bad row1722_addresses 200 85 = true := by decide +kernel

theorem row1722 : Transfer.Receipt (stencil GateBits.models[3]! 1236) (stencil GateBits.models[3]! 1722)
    beta1betaModes.m1236.bad beta1betaModes.m1722.bad := by
  refine ⟨.reverse,⟨[3,2,1,0,5,4],[1,0,2,3,5,4],[1,0,2,3,5,4]⟩,row1722_addresses,by decide +kernel,by decide +kernel,Transfer.checked_windows ?_⟩
  have h := (Transfer.window_join (Transfer.window_join row1722_window0 row1722_window1) row1722_window2)
  rw [row1722_length]
  exact h

theorem row1730 : Transfer.Receipt (stencil GateBits.models[3]! 1270) (stencil GateBits.models[3]! 1730)
    beta1betaModes.m1270.bad beta1betaModes.m1730.bad :=
  ⟨.reverse,⟨[3,2,1,0,5,4],[1,0,3,2,5,4],[1,0,3,2,5,4]⟩,(wordBlock 6 36 0x34e2cc2892061c31050010a08a385d7de71b65a59755849350f411).toArray,
    by decide +kernel,by decide +kernel,by decide +kernel⟩

def row1732_addresses : Array Nat := (wordBlock 10 60 0x5856258d6b4e93b541465354250d44501475394f52d384e54151548525514f93f5294c4f13d4b52e4bd294a9354ad2c4c9314cd344dd304d9274a1254992448e007fdfe7f5fc7edfa7e5f8 ++
      wordBlock 10 60 0x5c1716158e5b96f635725cd8f5d5745d9905b5795e9885f17d5f97f611815e1776098962d805b18661d836458a5ed8c5795f55d585a95259d5454d685a560595555595d56d5c591665655a ++
      wordBlock 10 60 0x6edbc6f5ad6b9ce6fdaf6c1cf6c9b16cdd06d1b5745b86d9b7701cd711c6721c1709c571dca725cc6f9ac64d94655a56659a6a19769da1661aa6a59b671926759e659a268dab67da0691a6 ++
      wordBlock 10 60 0x4c1e13c520f44d0bc3002c1407c20138540f8470c43277deb7c5e47c9f37d1d675de07b5d8765ee769db7bddd771de7c1d5785f774dd4795e77a5d2789e3799e87b1ea7d9f572dba6e5c3 ++
      wordBlock 10 60 0xd83a0fc431242a0180f0581b08825004510d0370ec401104a0ac07040170702309802154350e03c1044512c2c00c040300d060190e442120270a029020110481d140561184c0b42e0240a ++
      wordBlock 10 60 0x1dc781c88a1cc741fc80204821e47b1f87a1f48b23086210872207c20c891645a16c5c174571a4581806118c6619c5e17c6d1886c1c4651a86b1b8641a06f1c00503815068210900014c33 ++
      wordBlock 10 60 0x2f4be2fcc3310c0324c131cca32cd0330c2338cf258982688e2cc90248942a0aa2b49c280a42989525c99234b023c9124ca72a4ab26c9d28ca52c8ac27c9e288b42b8b12d4af284851d476 ++
      wordBlock 10 60 0x46121479194891046911374d13d0d3354d7364db3c8df384e3394ea3c0de348f6350d6360da370f3380e2390e63acf13dce73b4ec3e0e83b8ef3e4f53a4c82ecbc2d8cd2dcb82e4ba314c6 ++
      wordBlock 10 33 0xfa474fc3f90040904419084290c449144591b3ed1f3f4ff40503415074250b4351345517471204390f).toArray

theorem row1732_length : List.length beta1betaModes.m1246.bad = 513 := by decide +kernel

theorem row1732_window0 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,4,3,2,6,5],[1,0,4,3,2,6,5]⟩ (stencil GateBits.models[3]! 1246).kinds (stencil GateBits.models[3]! 1732).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1246.bad beta1betaModes.m1732.bad row1732_addresses 0 100 = true := by decide +kernel

theorem row1732_window1 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,4,3,2,6,5],[1,0,4,3,2,6,5]⟩ (stencil GateBits.models[3]! 1246).kinds (stencil GateBits.models[3]! 1732).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1246.bad beta1betaModes.m1732.bad row1732_addresses 100 100 = true := by decide +kernel

theorem row1732_window2 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,4,3,2,6,5],[1,0,4,3,2,6,5]⟩ (stencil GateBits.models[3]! 1246).kinds (stencil GateBits.models[3]! 1732).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1246.bad beta1betaModes.m1732.bad row1732_addresses 200 87 = true := by decide +kernel

theorem row1732_window3 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,4,3,2,6,5],[1,0,4,3,2,6,5]⟩ (stencil GateBits.models[3]! 1246).kinds (stencil GateBits.models[3]! 1732).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1246.bad beta1betaModes.m1732.bad row1732_addresses 287 70 = true := by decide +kernel

theorem row1732_window4 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,4,3,2,6,5],[1,0,4,3,2,6,5]⟩ (stencil GateBits.models[3]! 1246).kinds (stencil GateBits.models[3]! 1732).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1246.bad beta1betaModes.m1732.bad row1732_addresses 357 59 = true := by decide +kernel

theorem row1732_window5 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,4,3,2,6,5],[1,0,4,3,2,6,5]⟩ (stencil GateBits.models[3]! 1246).kinds (stencil GateBits.models[3]! 1732).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1246.bad beta1betaModes.m1732.bad row1732_addresses 416 53 = true := by decide +kernel

theorem row1732_window6 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,4,3,2,6,5],[1,0,4,3,2,6,5]⟩ (stencil GateBits.models[3]! 1246).kinds (stencil GateBits.models[3]! 1732).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1246.bad beta1betaModes.m1732.bad row1732_addresses 469 44 = true := by decide +kernel

theorem row1732 : Transfer.Receipt (stencil GateBits.models[3]! 1246) (stencil GateBits.models[3]! 1732)
    beta1betaModes.m1246.bad beta1betaModes.m1732.bad := by
  refine ⟨.reverse,⟨[3,2,1,0,5,4],[1,0,4,3,2,6,5],[1,0,4,3,2,6,5]⟩,row1732_addresses,by decide +kernel,by decide +kernel,Transfer.checked_windows ?_⟩
  have h := (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join row1732_window0 row1732_window1) row1732_window2) row1732_window3) row1732_window4) row1732_window5) row1732_window6)
  rw [row1732_length]
  exact h

theorem row1734 : Transfer.Receipt (stencil GateBits.models[3]! 1222) (stencil GateBits.models[3]! 1734)
    beta1betaModes.m1222.bad beta1betaModes.m1734.bad :=
  ⟨.reverse,⟨[3,2,1,0,5,4],[1,0,3,2,5,4],[1,0,3,2,5,4]⟩,(wordBlock 6 48 0x69b71d8a392599e7e085934e3d04524d851559728b3000421c824314612dbafaabb27a29).toArray,
    by decide +kernel,by decide +kernel,by decide +kernel⟩

def row1738_addresses : Array Nat := (wordBlock 9 60 0x4ea2940763fa6104743ba1d2a704f9c5027248a65428b49a78f68c4d288f883401f51a9b42240fc8e4e250de6e369b3d1eaf5fb3d3e5f1f93cfe6f177fbbdef0f83b9db ++
      wordBlock 9 60 0x5e34186ad5db217ad1622b94abe5432566cd5a2fd94b5692a54ca365b3154c06134d58b1593056eb867abd72c65829d48ce55b156c78441d4f29642a3cf486492252e73 ++
      wordBlock 9 60 0x97ce23b168bc82731e923f1caf481be1bd00783b1ccf77ac11f2df80bc5ad026cbadc4f676b69aed47d3edb6dd71b91deee7fba5c2f375361aafd6e39de4fe703a174c7 ++
      wordBlock 9 60 0xa45367b3fa2586b94aa5d8aa34caed4a67199b46e45089bcae390a85cd2471884cca43358d4a275298a4163f2e9841e6315954ee1b26884461d0f93c4a591392cb61906 ++
      wordBlock 9 60 0xbf63b2d9bc2dff0171c4dd6e573ba62af976c65df1b9fb768b2f86d05a2a96aadd428164b0526cd67a9da6b34eb1d0aab6ba2d5ad9469e4fa875eafd5e835aa7d62cb47 ++
      wordBlock 9 60 0xe07675fceec6b77fa5ed75761b1e0ef34dcad3ea353aae5eaf9bb7d67179fd6def1adf95bd5ef1784b85e3479cc3e632381c9e0b3b92cf653077db6e6b438fc4666f390 ++
      wordBlock 9 60 0xe86c3e2212080421e1285c1a140a8381e0c0884c30120b0403208050000404030240a010382c07b3da70b8fd0dc74b73c3e9eeb65d4e66d76dbbe475fa3c4df72749ae ++
      wordBlock 9 60 0x33190c65b2e12c984e26950a64f2c958a4582815c924a24154a23b229188e421e8e8783f22104803e218a8562d160d86a29198e07234180c45c281b8c85e261388c341c ++
      wordBlock 9 13 0x5d2f17cc068339a8c26535968d262).toArray

theorem row1738_length : List.length beta1betaModes.m1252.bad = 493 := by decide +kernel

theorem row1738_window0 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,4,3,2,6,5],[1,0,4,3,2,6,5]⟩ (stencil GateBits.models[3]! 1252).kinds (stencil GateBits.models[3]! 1738).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1252.bad beta1betaModes.m1738.bad row1738_addresses 0 100 = true := by decide +kernel

theorem row1738_window1 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,4,3,2,6,5],[1,0,4,3,2,6,5]⟩ (stencil GateBits.models[3]! 1252).kinds (stencil GateBits.models[3]! 1738).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1252.bad beta1betaModes.m1738.bad row1738_addresses 100 100 = true := by decide +kernel

theorem row1738_window2 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,4,3,2,6,5],[1,0,4,3,2,6,5]⟩ (stencil GateBits.models[3]! 1252).kinds (stencil GateBits.models[3]! 1738).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1252.bad beta1betaModes.m1738.bad row1738_addresses 200 87 = true := by decide +kernel

theorem row1738_window3 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,4,3,2,6,5],[1,0,4,3,2,6,5]⟩ (stencil GateBits.models[3]! 1252).kinds (stencil GateBits.models[3]! 1738).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1252.bad beta1betaModes.m1738.bad row1738_addresses 287 70 = true := by decide +kernel

theorem row1738_window4 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,4,3,2,6,5],[1,0,4,3,2,6,5]⟩ (stencil GateBits.models[3]! 1252).kinds (stencil GateBits.models[3]! 1738).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1252.bad beta1betaModes.m1738.bad row1738_addresses 357 59 = true := by decide +kernel

theorem row1738_window5 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,4,3,2,6,5],[1,0,4,3,2,6,5]⟩ (stencil GateBits.models[3]! 1252).kinds (stencil GateBits.models[3]! 1738).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1252.bad beta1betaModes.m1738.bad row1738_addresses 416 53 = true := by decide +kernel

theorem row1738_window6 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,4,3,2,6,5],[1,0,4,3,2,6,5]⟩ (stencil GateBits.models[3]! 1252).kinds (stencil GateBits.models[3]! 1738).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1252.bad beta1betaModes.m1738.bad row1738_addresses 469 24 = true := by decide +kernel

theorem row1738 : Transfer.Receipt (stencil GateBits.models[3]! 1252) (stencil GateBits.models[3]! 1738)
    beta1betaModes.m1252.bad beta1betaModes.m1738.bad := by
  refine ⟨.reverse,⟨[3,2,1,0,5,4],[1,0,4,3,2,6,5],[1,0,4,3,2,6,5]⟩,row1738_addresses,by decide +kernel,by decide +kernel,Transfer.checked_windows ?_⟩
  have h := (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join row1738_window0 row1738_window1) row1738_window2) row1738_window3) row1738_window4) row1738_window5) row1738_window6)
  rw [row1738_length]
  exact h

end Seven.GateSheet.beta1betaTransfers54
