module

public import Draft.Core.GateRowsData.alpha1betaModesPart0
public import Draft.Core.GateRowsData.beta1betaModesPart1
public import Draft.Core.GateTransferReceipt

@[expose] public section

/-! # Rule maps and permuted exception indices on the printed elementary gate -/

namespace Seven.GateSheet.beta1betaTransfers40

open GateBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def row600_addresses : Array Nat := (wordBlock 10 60 0x81e06d16c2b0ed8b67116def6bde0e82e0a8320d732c4b16deb7ef8be61183e10749d1b2acbb8ae39a668beafb75dd575abaaeed0b46589525595e56ba2e9801fc7f5ff7f9c6709c3715c4 ++
      wordBlock 10 60 0xceb39d23498a62ad334b6f9bf609836118561d88625868633f5d9ecaf2bdcb6d2b4e5d96a5996e5cbaaeb80750afabf92ed4b565ec5eecbb73772dc871dc972ac0b06d6b5e6197e60bcaf3 ++
      wordBlock 10 60 0xcc16a5af0fc3b31a6e9c7d9f7ccb335b16d5b96f5c5725cd70a86a2cf73c91245cd1757a5e77a290ca962d01635926c9b57a5dd785e57bd061f883427e9fb5f5a2681a1d19b86e74760181 ++
      wordBlock 10 60 0xc759c67753d4a87c4d8aa8ea46799fabaafa46929de769fa95a5a83a027fa0682691a574dd4699a76a1a99ea7bb32cd7e1f9a11d8765aa6adac6b5ed7bb2ecbdb06c5695956659d6862d8c ++
      wordBlock 10 60 0x706aa8e63a8de388c2318ee3cadab7a829faae6a9ae4290e40906709c7149324dc62749d65294f19c6b20c7d8d6398f6419264d946471b5f97f852156659565997661ae6bf1c66e3f8f63e ++
      wordBlock 10 60 0xc1eceb3e8aa2e2f8b22b8b62e76ddc9f27d775deacab382209785e277de0a328d88e24b82e184a138ca6e9bde5799e37922889e338661a8761eaa2a6a96a7aa6358da6298e99a6af4bd5c0 ++
      wordBlock 10 60 0x93a4fbbaef99e66992655d312d2a88a26acab6729cf22c8f24c96799e2c8b26e4b95bc6f5b26ce85a1b26c9ee6b9e5094698a5ef0bc6fcbf693a52b4ad69da7b08c270ac2e4691e8ea3f06 ++
      wordBlock 10 60 0xb1dba6ef29caf4fca20280e058117cc7b387bdf07c744d39a37c9f3b6adb86e1cac2b17d1f588a21b72ddbfaff89626c0b03c13057a9eb85a17c0301ae2b99224992b2ccd5dac3716cdb0c ++
      wordBlock 10 60 0x4702609c210814250c0f038641886304c12584471185a16c93248d6354b82dc8420c6819c3f0f82e0b482204800f03b0f42b0a82c6d1b66d715c8634d0f10d373e735ce741cf66b3bd46c6 ++
      wordBlock 10 60 0x574230884110090244d33509d2795e57cbf3014a52cef3c0c9328db370170595455405010cf34009020e0384df580370e14651c340ccc230466194d73604a12c5e17c03009274a0501451b ++
      wordBlock 10 60 0x2a4aa45d1822c892281b069392388f2ccb40340c42d0c3d4f61f07d1dc760741c21c882f0bb290a330cc4314c65314d31cc854953254945595732ccc334ce2709b2695a56d58564d13495c ++
      wordBlock 10 60 0x184b52d90d438701c50f440731c8a1288fb3f048125254984e13c4c135294a92b4b0e839ce6148534b52e374de3a8e915857150554bd304c5323b0eb160594cd341e478218851104547d20 ++
      wordBlock 10 60 0x1a46a4f93f388e3050155394f4651a06418258970280b41506445123ccf401c06511450441029ca8294a63fd003f4fe1b86d1bcad2b8ab2b101408af2c1034102f0c0ba2e4b12c90942860 ++
      wordBlock 10 60 0x521494e93b0d4362308d3c4f24f13d0c4320e8393e4fa3b4ee48d241b06b108431705d1e87b3dcf8455161d0751fc7e4751e44d142649841d0827ca0394e4541512f4be00001485224dd38 ++
      wordBlock 10 12 0x9025364da4d536501410781f0a428).toArray

theorem row600_length : List.length (alpha1betaModes.m1359.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1359).kinds)) = 852 := by decide +kernel

theorem row600_window0 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,3,2,1,5,4],[0,3,2,1,5,4]⟩ (stencil GateBits.models[10]! 1359).kinds (stencil GateBits.models[3]! 600).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1359.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1359).kinds)) beta1betaModes.m600.bad row600_addresses 0 100 = true := by decide +kernel

theorem row600_window1 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,3,2,1,5,4],[0,3,2,1,5,4]⟩ (stencil GateBits.models[10]! 1359).kinds (stencil GateBits.models[3]! 600).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1359.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1359).kinds)) beta1betaModes.m600.bad row600_addresses 100 100 = true := by decide +kernel

theorem row600_window2 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,3,2,1,5,4],[0,3,2,1,5,4]⟩ (stencil GateBits.models[10]! 1359).kinds (stencil GateBits.models[3]! 600).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1359.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1359).kinds)) beta1betaModes.m600.bad row600_addresses 200 87 = true := by decide +kernel

theorem row600_window3 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,3,2,1,5,4],[0,3,2,1,5,4]⟩ (stencil GateBits.models[10]! 1359).kinds (stencil GateBits.models[3]! 600).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1359.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1359).kinds)) beta1betaModes.m600.bad row600_addresses 287 70 = true := by decide +kernel

theorem row600_window4 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,3,2,1,5,4],[0,3,2,1,5,4]⟩ (stencil GateBits.models[10]! 1359).kinds (stencil GateBits.models[3]! 600).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1359.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1359).kinds)) beta1betaModes.m600.bad row600_addresses 357 59 = true := by decide +kernel

theorem row600_window5 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,3,2,1,5,4],[0,3,2,1,5,4]⟩ (stencil GateBits.models[10]! 1359).kinds (stencil GateBits.models[3]! 600).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1359.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1359).kinds)) beta1betaModes.m600.bad row600_addresses 416 53 = true := by decide +kernel

theorem row600_window6 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,3,2,1,5,4],[0,3,2,1,5,4]⟩ (stencil GateBits.models[10]! 1359).kinds (stencil GateBits.models[3]! 600).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1359.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1359).kinds)) beta1betaModes.m600.bad row600_addresses 469 48 = true := by decide +kernel

theorem row600_window7 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,3,2,1,5,4],[0,3,2,1,5,4]⟩ (stencil GateBits.models[10]! 1359).kinds (stencil GateBits.models[3]! 600).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1359.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1359).kinds)) beta1betaModes.m600.bad row600_addresses 517 44 = true := by decide +kernel

theorem row600_window8 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,3,2,1,5,4],[0,3,2,1,5,4]⟩ (stencil GateBits.models[10]! 1359).kinds (stencil GateBits.models[3]! 600).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1359.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1359).kinds)) beta1betaModes.m600.bad row600_addresses 561 41 = true := by decide +kernel

theorem row600_window9 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,3,2,1,5,4],[0,3,2,1,5,4]⟩ (stencil GateBits.models[10]! 1359).kinds (stencil GateBits.models[3]! 600).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1359.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1359).kinds)) beta1betaModes.m600.bad row600_addresses 602 39 = true := by decide +kernel

theorem row600_window10 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,3,2,1,5,4],[0,3,2,1,5,4]⟩ (stencil GateBits.models[10]! 1359).kinds (stencil GateBits.models[3]! 600).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1359.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1359).kinds)) beta1betaModes.m600.bad row600_addresses 641 36 = true := by decide +kernel

theorem row600_window11 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,3,2,1,5,4],[0,3,2,1,5,4]⟩ (stencil GateBits.models[10]! 1359).kinds (stencil GateBits.models[3]! 600).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1359.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1359).kinds)) beta1betaModes.m600.bad row600_addresses 677 35 = true := by decide +kernel

theorem row600_window12 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,3,2,1,5,4],[0,3,2,1,5,4]⟩ (stencil GateBits.models[10]! 1359).kinds (stencil GateBits.models[3]! 600).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1359.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1359).kinds)) beta1betaModes.m600.bad row600_addresses 712 33 = true := by decide +kernel

theorem row600_window13 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,3,2,1,5,4],[0,3,2,1,5,4]⟩ (stencil GateBits.models[10]! 1359).kinds (stencil GateBits.models[3]! 600).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1359.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1359).kinds)) beta1betaModes.m600.bad row600_addresses 745 32 = true := by decide +kernel

theorem row600_window14 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,3,2,1,5,4],[0,3,2,1,5,4]⟩ (stencil GateBits.models[10]! 1359).kinds (stencil GateBits.models[3]! 600).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1359.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1359).kinds)) beta1betaModes.m600.bad row600_addresses 777 30 = true := by decide +kernel

theorem row600_window15 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,3,2,1,5,4],[0,3,2,1,5,4]⟩ (stencil GateBits.models[10]! 1359).kinds (stencil GateBits.models[3]! 600).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1359.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1359).kinds)) beta1betaModes.m600.bad row600_addresses 807 29 = true := by decide +kernel

theorem row600_window16 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,3,2,1,5,4],[0,3,2,1,5,4]⟩ (stencil GateBits.models[10]! 1359).kinds (stencil GateBits.models[3]! 600).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1359.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1359).kinds)) beta1betaModes.m600.bad row600_addresses 836 16 = true := by decide +kernel

theorem row600 : Transfer.Receipt (stencil GateBits.models[10]! 1359) (stencil GateBits.models[3]! 600)
    (alpha1betaModes.m1359.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1359).kinds)) beta1betaModes.m600.bad := by
  refine ⟨.restore ⟨2,5,3,1⟩,⟨[3,2,0,1,4,0],[0,3,2,1,5,4],[0,3,2,1,5,4]⟩,row600_addresses,by decide +kernel,by decide +kernel,Transfer.checked_windows ?_⟩
  have h := (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join row600_window0 row600_window1) row600_window2) row600_window3) row600_window4) row600_window5) row600_window6) row600_window7) row600_window8) row600_window9) row600_window10) row600_window11) row600_window12) row600_window13) row600_window14) row600_window15) row600_window16)
  rw [row600_length]
  exact h

end Seven.GateSheet.beta1betaTransfers40
