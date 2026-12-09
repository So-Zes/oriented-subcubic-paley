module

public import Draft.Core.GateRowsData.alpha1betaModesPart0
public import Draft.Core.GateRowsData.alpha1betaModesPart6
public import Draft.Core.GateRowsData.beta1betaModesPart2
public import Draft.Core.GateRowsData.beta1betaModesPart3
public import Draft.Core.GateTransferReceipt

@[expose] public section

/-! # Rule maps and permuted exception indices on the printed elementary gate -/

namespace Seven.GateSheet.beta1betaTransfers69

open GateBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def row2940_addresses : Array Nat := (wordBlock 9 60 0x259601b188bc4c5b1216360191903c9c602f0280a3e351cca24afa2f172390208bd9f109970906252074bc9d2b28c0412d476c0e341c2515c0c04694524926170ec9201 ++
      wordBlock 9 60 0x2fb81f2412eb7dfa402d9188add7e110c0dc6d35da6cf243388f1b1f8f9c8166d83c140887c804c37874784a36158aa231d148e851109089c710b8441078d979415923d ++
      wordBlock 9 60 0x29b79c50c650c8a85a0a3dddf2c0e934462279ca8424c103c6521f283c25a1e27bb9d2e70c3a0321b80069fc337a3adeaec05bfd9a626639a1acb1a154c21721b85f642 ++
      wordBlock 9 60 0xb5596869599a5eaa83425d92751a4dc2a54a5853ee34da75a4d98ac4df16779ba5eaea85c328efd7d98c18b3159841c27162b355a12391359a20085055d40309041cae3 ++
      wordBlock 9 60 0xd1686b75dab99b2e8cacd6aa788cfd10f69253ae955843d598ce783ad88f9643fd86c0c5a857abf853ca858c65b95b2768960dae74885fa411f6e9c2397c8db6cdd16c2 ++
      wordBlock 9 60 0xd1d14faac5db232cb1c6ab550aba350168b8a5e331787c09cf0476c026e997bbfe61149a59193213635250e471c7cd4e09937e4a686e4c646646d4b638d268aa31eb956 ++
      wordBlock 9 60 0xd02a73ca650672849f5be6e829e5b66a7e9d5aa95499d9f2897399cae4d7958b45e3286b43af4c7a53bdbee7839e1d1229c6259d0da6414f5813961ddd5eaea42028f63 ++
      wordBlock 9 3 0x204fda4).toArray

theorem row2940_length : List.length alpha1betaModes.m1109.bad = 423 := by decide +kernel

theorem row2940_window0 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[3,0,2,1,4,5],[1,3,2,0,4,5]⟩ (stencil GateBits.models[1]! 1109).kinds (stencil GateBits.models[3]! 2940).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1109.bad beta1betaModes.m2940.bad row2940_addresses 0 100 = true := by decide +kernel

theorem row2940_window1 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[3,0,2,1,4,5],[1,3,2,0,4,5]⟩ (stencil GateBits.models[1]! 1109).kinds (stencil GateBits.models[3]! 2940).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1109.bad beta1betaModes.m2940.bad row2940_addresses 100 100 = true := by decide +kernel

theorem row2940_window2 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[3,0,2,1,4,5],[1,3,2,0,4,5]⟩ (stencil GateBits.models[1]! 1109).kinds (stencil GateBits.models[3]! 2940).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1109.bad beta1betaModes.m2940.bad row2940_addresses 200 87 = true := by decide +kernel

theorem row2940_window3 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[3,0,2,1,4,5],[1,3,2,0,4,5]⟩ (stencil GateBits.models[1]! 1109).kinds (stencil GateBits.models[3]! 2940).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1109.bad beta1betaModes.m2940.bad row2940_addresses 287 70 = true := by decide +kernel

theorem row2940_window4 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[3,0,2,1,4,5],[1,3,2,0,4,5]⟩ (stencil GateBits.models[1]! 1109).kinds (stencil GateBits.models[3]! 2940).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1109.bad beta1betaModes.m2940.bad row2940_addresses 357 59 = true := by decide +kernel

theorem row2940_window5 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[3,0,2,1,4,5],[1,3,2,0,4,5]⟩ (stencil GateBits.models[1]! 1109).kinds (stencil GateBits.models[3]! 2940).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1109.bad beta1betaModes.m2940.bad row2940_addresses 416 7 = true := by decide +kernel

theorem row2940 : Transfer.Receipt (stencil GateBits.models[1]! 1109) (stencil GateBits.models[3]! 2940)
    alpha1betaModes.m1109.bad beta1betaModes.m2940.bad := by
  refine ⟨.restore ⟨0,4,1,0⟩,⟨[1,0,2,3,0,4],[3,0,2,1,4,5],[1,3,2,0,4,5]⟩,row2940_addresses,by decide +kernel,by decide +kernel,Transfer.checked_windows ?_⟩
  have h := (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join row2940_window0 row2940_window1) row2940_window2) row2940_window3) row2940_window4) row2940_window5)
  rw [row2940_length]
  exact h

def row2947_addresses : Array Nat := (wordBlock 10 60 0x4ac095f90440d02405003fcfe3f5a55715d5c8180b957569276dc2b131436a51b0fd9b3e4f83dcf63d4f43ccf25598f6d10c16c6a4283a1a1080e05d19c5a0d437160650318408140109aa ++
      wordBlock 10 60 0x4d4554c93b6581613c0d5299e6745256d7106c3065d3d650151398e649874fd6607d4c3b8ed3b0eb3a8e93a0e757d700642f5b83c5a4216c17a5e4314f193050516e9286e02c135b36c983 ++
      wordBlock 10 60 0x5e1ad699a2550f03bd68009371216c4a53e5bd120f454184065896b05c2d5a847141956f9994b00e6358a6c54851581419056912e54d2d005134410e48863475266ec2912c415dd4f5385f ++
      wordBlock 10 60 0x3ecfa5551845c0045032641b54345c5d83b5d43600c0f62185509655917b115ae1183e1019f670f15492004d234e1744583415c640201247dbc0a04a4781a5796d6696059c235254658d82 ++
      wordBlock 10 60 0x4691954558444536d93a42c69179391640461947094240741e41d7d111ab69d304bda05414d4853409d2a4d973454331586201d316601c124264cc2a6e5616f54b62d896011c10daf6a1a3 ++
      wordBlock 10 60 0x2ae069d47f3367033a6b9820b209c57a9e8890b3395e378a07812781f8cb7f2008e23b9688d292338d9cb71dbf5659143c604946b42439490660158c0441002c0a089415117f5f1ac3f1a1 ++
      wordBlock 10 60 0x8320d1cc74252422ee5e9762d8b22b8a86d7b6212c0e2878db86a4e1ca11701fd8e4a28de59240a82949f2861299a659908420c959364c349da765d77606c8f657238a79509d93dcc9065f ++
      wordBlock 10 60 0x708d7344d08c5db759d4875d294e6f85a109aa687424b925ca711dc7e22f79e232c8e37ace0390df376329864791a452a8a92f0d385e187d9f57cdf41b9e4808c880677204c7328c431a0e ++
      wordBlock 10 60 0x1c6199cc9130c9a86df11d6299a6677ecbd70df92c5ec385ff1f47b1ea587bca62ba56280ad852622fdc8300b92e8d4705dd7dde59da3e21ccc21a743163a28c8f2dcb62d61325dcd910d6 ++
      wordBlock 10 60 0x7ba40956722309e2e07089a511e4da940c1855f283dcf780ac77cd577a228207739876880de80cc92023422c8822663261ce2649324a432f9c67ea2e755e68161c26df082a1f96c7c2bcdc ++
      wordBlock 10 33 0x1fe74e3c3666e826258fe711e08a33c6f9726d270b49b0d88a08589c967864a921c98c1e974635948c2).toArray

theorem row2947_length : List.length alpha1betaModes.m1092.bad = 633 := by decide +kernel

theorem row2947_window0 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[4,0,2,3,1,5,6],[1,4,2,3,0,5,6]⟩ (stencil GateBits.models[1]! 1092).kinds (stencil GateBits.models[3]! 2947).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1092.bad beta1betaModes.m2947.bad row2947_addresses 0 100 = true := by decide +kernel

theorem row2947_window1 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[4,0,2,3,1,5,6],[1,4,2,3,0,5,6]⟩ (stencil GateBits.models[1]! 1092).kinds (stencil GateBits.models[3]! 2947).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1092.bad beta1betaModes.m2947.bad row2947_addresses 100 100 = true := by decide +kernel

theorem row2947_window2 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[4,0,2,3,1,5,6],[1,4,2,3,0,5,6]⟩ (stencil GateBits.models[1]! 1092).kinds (stencil GateBits.models[3]! 2947).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1092.bad beta1betaModes.m2947.bad row2947_addresses 200 87 = true := by decide +kernel

theorem row2947_window3 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[4,0,2,3,1,5,6],[1,4,2,3,0,5,6]⟩ (stencil GateBits.models[1]! 1092).kinds (stencil GateBits.models[3]! 2947).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1092.bad beta1betaModes.m2947.bad row2947_addresses 287 70 = true := by decide +kernel

theorem row2947_window4 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[4,0,2,3,1,5,6],[1,4,2,3,0,5,6]⟩ (stencil GateBits.models[1]! 1092).kinds (stencil GateBits.models[3]! 2947).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1092.bad beta1betaModes.m2947.bad row2947_addresses 357 59 = true := by decide +kernel

theorem row2947_window5 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[4,0,2,3,1,5,6],[1,4,2,3,0,5,6]⟩ (stencil GateBits.models[1]! 1092).kinds (stencil GateBits.models[3]! 2947).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1092.bad beta1betaModes.m2947.bad row2947_addresses 416 53 = true := by decide +kernel

theorem row2947_window6 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[4,0,2,3,1,5,6],[1,4,2,3,0,5,6]⟩ (stencil GateBits.models[1]! 1092).kinds (stencil GateBits.models[3]! 2947).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1092.bad beta1betaModes.m2947.bad row2947_addresses 469 48 = true := by decide +kernel

theorem row2947_window7 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[4,0,2,3,1,5,6],[1,4,2,3,0,5,6]⟩ (stencil GateBits.models[1]! 1092).kinds (stencil GateBits.models[3]! 2947).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1092.bad beta1betaModes.m2947.bad row2947_addresses 517 44 = true := by decide +kernel

theorem row2947_window8 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[4,0,2,3,1,5,6],[1,4,2,3,0,5,6]⟩ (stencil GateBits.models[1]! 1092).kinds (stencil GateBits.models[3]! 2947).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1092.bad beta1betaModes.m2947.bad row2947_addresses 561 41 = true := by decide +kernel

theorem row2947_window9 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[4,0,2,3,1,5,6],[1,4,2,3,0,5,6]⟩ (stencil GateBits.models[1]! 1092).kinds (stencil GateBits.models[3]! 2947).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1092.bad beta1betaModes.m2947.bad row2947_addresses 602 31 = true := by decide +kernel

theorem row2947 : Transfer.Receipt (stencil GateBits.models[1]! 1092) (stencil GateBits.models[3]! 2947)
    alpha1betaModes.m1092.bad beta1betaModes.m2947.bad := by
  refine ⟨.restore ⟨0,4,1,0⟩,⟨[1,0,2,3,0,4],[4,0,2,3,1,5,6],[1,4,2,3,0,5,6]⟩,row2947_addresses,by decide +kernel,by decide +kernel,Transfer.checked_windows ?_⟩
  have h := (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join row2947_window0 row2947_window1) row2947_window2) row2947_window3) row2947_window4) row2947_window5) row2947_window6) row2947_window7) row2947_window8) row2947_window9)
  rw [row2947_length]
  exact h

end Seven.GateSheet.beta1betaTransfers69
