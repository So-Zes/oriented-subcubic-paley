module

public import Draft.Core.GateRowsData.beta1betaModesPart0
public import Draft.Core.GateTransferReceipt

@[expose] public section

/-! # Rule maps and permuted exception indices on the printed elementary gate -/

namespace Seven.GateSheet.beta1betaTransfers118

open GateBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def row3420_addresses : Array Nat := (wordBlock 9 60 0xb6dbae570b8e0f0382abd82cb64b158ea35ab0d9aa558acd6eb94eb3d3ea153b4536ab56aa57abf5d9acde85439fd0681469b4ea713c9ccee89479ecfa8b4ca452a9749 ++
      wordBlock 9 60 0xd36a34ba7d6ebb399fd168f41a9d7ec363b3da6d72d97c3e1b1d8fcc6672191cd623138dc9617158bc66572794bc5aed973bcdf2f77ac25dafb74bbdfadf69badff016a ++
      wordBlock 9 60 0x1c0cc6a361b8d3b5dbe974fabdce6f53ade0e773fbdddf0f8ba1d1eff5fb1d9de6f781c1dbee38bc6e46fb87c2dceeb7fc9ddf138fcae5f336da1d26ab3b9ed5e6f59b2 ++
      wordBlock 9 60 0x431c8e66f361acdc6d3419ce071331a4d45a30188c2632e96cb85e2f990ca5229938a04f28950b2552b960ac4926134944b1f90082421f1208e3d2311486441e0e4763a ++
      wordBlock 9 60 0x63b2142a453aa95aae55ab164af582c54ab35a22d149c4f27d3a8d462592e9048a4d28924c2652a9a4da251e8e3ba0d048442a0510873e9f0f0793d1fcfc753a1d8f680 ++
      wordBlock 9 60 0x8142a110981c160cfb7e3b5fcfd67b4196ca6b36db8dd6f37da2d26bb61b2cc66b69c0ce69b55a8bb64ad54cb65128d70b7502f580c16130d88bc5faf950a95cae98ac6 ++
      wordBlock 9 60 0x8c49a4b1293c32211189c7a3f209148e5328954ae592d974be610d874c6651499cd1dcff70c0202e272b9dccea74bb1e6f077bc5e4f47abd9eee875be1c8e37cbea0907 ++
      wordBlock 9 60 0x180c45c2c1489c502a1588c4420108904c250d07c361d0f07032140b0602e15098481a0f080441c0c0402c120a038100a0600008020385c3e43248dc66351d8e4562d17 ++
      wordBlock 9 3 0xc85a2f).toArray

theorem row3420_length : List.length beta1betaModes.m1800.bad = 483 := by decide +kernel

theorem row3420_window0 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 1800).kinds (stencil GateBits.models[3]! 3420).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1800.bad beta1betaModes.m3420.bad row3420_addresses 0 100 = true := by decide +kernel

theorem row3420_window1 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 1800).kinds (stencil GateBits.models[3]! 3420).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1800.bad beta1betaModes.m3420.bad row3420_addresses 100 100 = true := by decide +kernel

theorem row3420_window2 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 1800).kinds (stencil GateBits.models[3]! 3420).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1800.bad beta1betaModes.m3420.bad row3420_addresses 200 87 = true := by decide +kernel

theorem row3420_window3 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 1800).kinds (stencil GateBits.models[3]! 3420).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1800.bad beta1betaModes.m3420.bad row3420_addresses 287 70 = true := by decide +kernel

theorem row3420_window4 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 1800).kinds (stencil GateBits.models[3]! 3420).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1800.bad beta1betaModes.m3420.bad row3420_addresses 357 59 = true := by decide +kernel

theorem row3420_window5 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 1800).kinds (stencil GateBits.models[3]! 3420).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1800.bad beta1betaModes.m3420.bad row3420_addresses 416 53 = true := by decide +kernel

theorem row3420_window6 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 1800).kinds (stencil GateBits.models[3]! 3420).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1800.bad beta1betaModes.m3420.bad row3420_addresses 469 14 = true := by decide +kernel

theorem row3420 : Transfer.Receipt (stencil GateBits.models[3]! 1800) (stencil GateBits.models[3]! 3420)
    beta1betaModes.m1800.bad beta1betaModes.m3420.bad := by
  refine ⟨.reverse,⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩,row3420_addresses,by decide +kernel,by decide +kernel,Transfer.checked_windows ?_⟩
  have h := (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join row3420_window0 row3420_window1) row3420_window2) row3420_window3) row3420_window4) row3420_window5) row3420_window6)
  rw [row3420_length]
  exact h

end Seven.GateSheet.beta1betaTransfers118
