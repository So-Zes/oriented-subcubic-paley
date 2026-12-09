module

public import Draft.Core.GateRowsData.alpha1betaModesPart0
public import Draft.Core.GateRowsData.beta1betaModesPart3
public import Draft.Core.GateTransferReceipt

@[expose] public section

/-! # Rule maps and permuted exception indices on the printed elementary gate -/

namespace Seven.GateSheet.beta1betaTransfers123

open GateBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def row3652_addresses : Array Nat := (wordBlock 10 60 0x6d5b427817058150506b59013049b36c9b16bdb058c110400f0380d031ae6b5ac5896102c0a024088621701c065815f578050100300a168561484e12004006ada96a9a869d5d5715b56959 ++
      wordBlock 10 60 0x2248825494795e6248935ad6a4952448d224852047d1e7909b475a50a42821c2709a1183e108360e094246989f08c22830210820b1a81f078865a56859d665941d0701b06a0a8260806418 ++
      wordBlock 10 60 0x2053b4e86d1b0809324b6f9bd1f47c4e5384dd364d5344cd3292a491fc7e8721b215316f1bb6ea4d211302692f4ba1a8652d4b12b4a929265e278c986ddb64a1705bd6e25d6d5b09649d26 ++
      wordBlock 10 60 0x19d455109c2763a1994394e525cd740b42c946508c6328c24f93a2b8ba2f8b22d605826017f5f57e5f17b8d2350ac2a701bf8cd7a5e5775e1765d5b96e083209725c542505404fd3e4f53c ++
      wordBlock 10 60 0x616577edfa7f5fc755d67ddf60bc2e95656952008060380a05812398e0657c5f2192378d9ef7c063188611815555153549515414f538695354c709c152d4a5254851d8460c68519f57d1f3 ++
      wordBlock 10 60 0x16c370da3f901d7769db761d9661978fa3d659950d434691a3689a167da08ee3c77de00cc326759e786078199c66d99669dc775de74dd4745d296a5d97a5c96dff7f9f97e259960310c186 ++
      wordBlock 10 60 0x8761e11c4688e228962455875282439104511242904791e0771da4792043108411019364990646469147b1e83f0fa2889e639903d0f03b0ea62984390e26097c5e17c5c1762a8a6669945a ++
      wordBlock 10 60 0x1498861c8f238a3241cb729c9721571b88d71dc6714a228594711c31445079de813c4e73dd07b9ed1344c12c4a7adec1605915857739cd7a9e9150551244887e218808c22dcc1c87422873 ++
      wordBlock 10 60 0x3828ca368aa2d0541a6a9a6ccb36ce9a267472cab2ec9b2316c5f4ad2f14c56e1b8ac1b029ba7288a26e4b96e3a669aa6286a1e8563d8e634701be2629871294a76318b629895609129053 ++
      wordBlock 10 60 0x4128ea3ed2b46f3bd32ecb6f2bc50140b3ccecff400b92e328c9f26c96729c507422709bf24c8e6e9b722c872046e9da790942a9fa832bcb2d0b3f2aca6c7b1ac5b126c9acdf37ac2b0ce1 ++
      wordBlock 10 60 0xbf6fc38ce2beefabe6789dcf4be2f7bdaf59da752f4bc2ecbab72dbb76de9d273c0700cf73ebfaffceb39ce3373f4fecdb353ecfcbbef03e4facd333ccb31bb6eebb0f73e0f53db30cbd03 ++
      wordBlock 10 60 0xaf705c10b12c2bfaf8af2babaaef12c4cad2b2adab8d334aacaaea9aa8cf338d134346d1f45aa2a7374dcd1343d0b41adab5aceb436cda364d8cff40acab135cd6b82dfc0b03abeb0354d4 ++
      wordBlock 10 60 0xb62d744d14d4f52a0a81455163aceaa027fc7f1e9fa7d30cc2304c02fcbe9f27b45d189ea79c4311c3f0e2a4a82acaaadeb8ae70cc370bc28b72db09c20b52d297a5b48d2706c1cb32cabc ++
      wordBlock 10 60 0x4451243d10a96a6c771c330cd42d0ca92a3a86a2328cb320c93ccf2b4ed4b56d6b6ad9b9ee631cc63b0edbaeeaba2e93c0f13b8efc6319314c4c6b1bd334d4651ad3f4ea12833a4e839ce6 ++
      wordBlock 10 12 0xa5694d4750394e44350ea4e92a4291).toArray

theorem row3652_length : List.length alpha1betaModes.m1359.bad = 852 := by decide +kernel

theorem row3652_window0 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[3,0,1,2,4,5],[1,2,3,0,4,5]⟩ (stencil GateBits.models[1]! 1359).kinds (stencil GateBits.models[3]! 3652).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1359.bad beta1betaModes.m3652.bad row3652_addresses 0 100 = true := by decide +kernel

theorem row3652_window1 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[3,0,1,2,4,5],[1,2,3,0,4,5]⟩ (stencil GateBits.models[1]! 1359).kinds (stencil GateBits.models[3]! 3652).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1359.bad beta1betaModes.m3652.bad row3652_addresses 100 100 = true := by decide +kernel

theorem row3652_window2 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[3,0,1,2,4,5],[1,2,3,0,4,5]⟩ (stencil GateBits.models[1]! 1359).kinds (stencil GateBits.models[3]! 3652).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1359.bad beta1betaModes.m3652.bad row3652_addresses 200 87 = true := by decide +kernel

theorem row3652_window3 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[3,0,1,2,4,5],[1,2,3,0,4,5]⟩ (stencil GateBits.models[1]! 1359).kinds (stencil GateBits.models[3]! 3652).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1359.bad beta1betaModes.m3652.bad row3652_addresses 287 70 = true := by decide +kernel

theorem row3652_window4 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[3,0,1,2,4,5],[1,2,3,0,4,5]⟩ (stencil GateBits.models[1]! 1359).kinds (stencil GateBits.models[3]! 3652).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1359.bad beta1betaModes.m3652.bad row3652_addresses 357 59 = true := by decide +kernel

theorem row3652_window5 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[3,0,1,2,4,5],[1,2,3,0,4,5]⟩ (stencil GateBits.models[1]! 1359).kinds (stencil GateBits.models[3]! 3652).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1359.bad beta1betaModes.m3652.bad row3652_addresses 416 53 = true := by decide +kernel

theorem row3652_window6 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[3,0,1,2,4,5],[1,2,3,0,4,5]⟩ (stencil GateBits.models[1]! 1359).kinds (stencil GateBits.models[3]! 3652).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1359.bad beta1betaModes.m3652.bad row3652_addresses 469 48 = true := by decide +kernel

theorem row3652_window7 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[3,0,1,2,4,5],[1,2,3,0,4,5]⟩ (stencil GateBits.models[1]! 1359).kinds (stencil GateBits.models[3]! 3652).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1359.bad beta1betaModes.m3652.bad row3652_addresses 517 44 = true := by decide +kernel

theorem row3652_window8 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[3,0,1,2,4,5],[1,2,3,0,4,5]⟩ (stencil GateBits.models[1]! 1359).kinds (stencil GateBits.models[3]! 3652).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1359.bad beta1betaModes.m3652.bad row3652_addresses 561 41 = true := by decide +kernel

theorem row3652_window9 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[3,0,1,2,4,5],[1,2,3,0,4,5]⟩ (stencil GateBits.models[1]! 1359).kinds (stencil GateBits.models[3]! 3652).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1359.bad beta1betaModes.m3652.bad row3652_addresses 602 39 = true := by decide +kernel

theorem row3652_window10 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[3,0,1,2,4,5],[1,2,3,0,4,5]⟩ (stencil GateBits.models[1]! 1359).kinds (stencil GateBits.models[3]! 3652).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1359.bad beta1betaModes.m3652.bad row3652_addresses 641 36 = true := by decide +kernel

theorem row3652_window11 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[3,0,1,2,4,5],[1,2,3,0,4,5]⟩ (stencil GateBits.models[1]! 1359).kinds (stencil GateBits.models[3]! 3652).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1359.bad beta1betaModes.m3652.bad row3652_addresses 677 35 = true := by decide +kernel

theorem row3652_window12 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[3,0,1,2,4,5],[1,2,3,0,4,5]⟩ (stencil GateBits.models[1]! 1359).kinds (stencil GateBits.models[3]! 3652).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1359.bad beta1betaModes.m3652.bad row3652_addresses 712 33 = true := by decide +kernel

theorem row3652_window13 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[3,0,1,2,4,5],[1,2,3,0,4,5]⟩ (stencil GateBits.models[1]! 1359).kinds (stencil GateBits.models[3]! 3652).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1359.bad beta1betaModes.m3652.bad row3652_addresses 745 32 = true := by decide +kernel

theorem row3652_window14 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[3,0,1,2,4,5],[1,2,3,0,4,5]⟩ (stencil GateBits.models[1]! 1359).kinds (stencil GateBits.models[3]! 3652).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1359.bad beta1betaModes.m3652.bad row3652_addresses 777 30 = true := by decide +kernel

theorem row3652_window15 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[3,0,1,2,4,5],[1,2,3,0,4,5]⟩ (stencil GateBits.models[1]! 1359).kinds (stencil GateBits.models[3]! 3652).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1359.bad beta1betaModes.m3652.bad row3652_addresses 807 29 = true := by decide +kernel

theorem row3652_window16 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[3,0,1,2,4,5],[1,2,3,0,4,5]⟩ (stencil GateBits.models[1]! 1359).kinds (stencil GateBits.models[3]! 3652).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1359.bad beta1betaModes.m3652.bad row3652_addresses 836 16 = true := by decide +kernel

theorem row3652 : Transfer.Receipt (stencil GateBits.models[1]! 1359) (stencil GateBits.models[3]! 3652)
    alpha1betaModes.m1359.bad beta1betaModes.m3652.bad := by
  refine ⟨.restore ⟨0,4,1,0⟩,⟨[1,0,2,3,0,4],[3,0,1,2,4,5],[1,2,3,0,4,5]⟩,row3652_addresses,by decide +kernel,by decide +kernel,Transfer.checked_windows ?_⟩
  have h := (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join row3652_window0 row3652_window1) row3652_window2) row3652_window3) row3652_window4) row3652_window5) row3652_window6) row3652_window7) row3652_window8) row3652_window9) row3652_window10) row3652_window11) row3652_window12) row3652_window13) row3652_window14) row3652_window15) row3652_window16)
  rw [row3652_length]
  exact h

end Seven.GateSheet.beta1betaTransfers123
