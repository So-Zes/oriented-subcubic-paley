module

public import Draft.Core.GateRowsData.alpha1betaModesPart5
public import Draft.Core.GateRowsData.beta1betaModesPart0
public import Draft.Core.GateRowsData.beta1betaModesPart1
public import Draft.Core.GateRowsData.beta1betaModesPart2
public import Draft.Core.GateRowsData.beta1betaModesPart3
public import Draft.Core.GateRowsData.beta1betaModesPart4
public import Draft.Core.GateTransferReceipt

@[expose] public section

/-! # Rule maps and permuted exception indices on the printed elementary gate -/

namespace Seven.GateSheet.beta1betaTransfers154

open GateBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem row4438 : Transfer.Receipt (stencil GateBits.models[1]! 1555) (stencil GateBits.models[3]! 4438)
    alpha1betaModes.m1555.bad beta1betaModes.m4438.bad :=
  ⟨.restore ⟨0,4,1,0⟩,⟨[1,0,2,3,0,4],[4,0,3,1,2,5],[1,3,4,2,0,5]⟩,(wordBlock 4 9 0x543210687).toArray,
    by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem row4440 : Transfer.Receipt (stencil GateBits.models[1]! 1573) (stencil GateBits.models[3]! 4440)
    alpha1betaModes.m1573.bad beta1betaModes.m4440.bad :=
  ⟨.restore ⟨0,4,1,0⟩,⟨[1,0,2,3,0,4],[4,0,3,1,2,5],[1,3,4,2,0,5]⟩,(wordBlock 6 39 0x1f8043c220139b98a59101c88949565a8d77432c791015460d78c846953).toArray,
    by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem row4460 : Transfer.Receipt (stencil GateBits.models[3]! 2406) (stencil GateBits.models[3]! 4460)
    beta1betaModes.m2406.bad beta1betaModes.m4460.bad :=
  ⟨.reverse,⟨[3,2,1,0,5,4],[1,0,3,2,5,4],[1,0,3,2,5,4]⟩,(wordBlock 7 60 0x68e553a7d0a32b62d56285eedfc38eb59366ef20444eb99922c690241038997388528b1e7c3893628a183a8930c2044a993c8c30d ++
      wordBlock 7 48 0x8080030a075eac7a2752af6efe4d33e9d8b9830e59342a59bb3734a97571679946b5abd21c3d83154b0).toArray,
    by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem row4462 : Transfer.Receipt (stencil GateBits.models[3]! 2382) (stencil GateBits.models[3]! 4462)
    beta1betaModes.m2382.bad beta1betaModes.m4462.bad :=
  ⟨.reverse,⟨[3,2,1,0,5,4],[1,0,3,2,5,4],[1,0,3,2,5,4]⟩,(wordBlock 3 6 0x254c8).toArray,
    by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem row4466 : Transfer.Receipt (stencil GateBits.models[3]! 2412) (stencil GateBits.models[3]! 4466)
    beta1betaModes.m2412.bad beta1betaModes.m4466.bad :=
  ⟨.reverse,⟨[3,2,1,0,5,4],[1,0,3,2,5,4],[1,0,3,2,5,4]⟩,(wordBlock 6 36 0x810144d244e3d030d28b2481c60c416389e7e085d65a71b556617).toArray,
    by decide +kernel,by decide +kernel,by decide +kernel⟩

def row4468_addresses : Array Nat := (wordBlock 9 60 0x381a8d6733a1d4ec77389c8f4624923cf67c3e9f8f07941a110a8643a05048a45a311a8e3fa21209344958ae582c968a8554017522942f17cc0612d970a0522713ca651 ++
      wordBlock 9 60 0x56add70b95d2d16ab65f2fd80c1592edaad35e2f58ac663b2184c3623319ace67b2594cb4c265349b4aa592e9f59a81a8d150a89389d4f194cc67341a4c664361b4dc6f ++
      wordBlock 9 60 0x88c2e18f4894561b0e87b71bad76c365b4db71b91bcdf72c5e26e070b89d6ec7339dd0e9753c9e70376c5a28ee77bc1e2d653aa152aa522954cae57a8da0d2582c556ac ++
      wordBlock 9 60 0x148ac582a100843c261388c481d110a04a1f0c86c381a0a8582e180483c1610050341c0c0884826148cc61f4fb7abd9eef87cc0604fc7ebf9ff0084c2a09058341e1110 ++
      wordBlock 9 42 0xe0802818080201804004d2612c94492411c8c451f0fc7441210e48043220f07a3b170c45e371c0cc682d190d46c30).toArray

theorem row4468_length : List.length beta1betaModes.m2388.bad = 282 := by decide +kernel

theorem row4468_window0 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,4,2,3,6,5],[1,0,3,4,2,6,5]⟩ (stencil GateBits.models[3]! 2388).kinds (stencil GateBits.models[3]! 4468).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2388.bad beta1betaModes.m4468.bad row4468_addresses 0 100 = true := by decide +kernel

theorem row4468_window1 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,4,2,3,6,5],[1,0,3,4,2,6,5]⟩ (stencil GateBits.models[3]! 2388).kinds (stencil GateBits.models[3]! 4468).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2388.bad beta1betaModes.m4468.bad row4468_addresses 100 100 = true := by decide +kernel

theorem row4468_window2 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,4,2,3,6,5],[1,0,3,4,2,6,5]⟩ (stencil GateBits.models[3]! 2388).kinds (stencil GateBits.models[3]! 4468).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2388.bad beta1betaModes.m4468.bad row4468_addresses 200 82 = true := by decide +kernel

theorem row4468 : Transfer.Receipt (stencil GateBits.models[3]! 2388) (stencil GateBits.models[3]! 4468)
    beta1betaModes.m2388.bad beta1betaModes.m4468.bad := by
  refine ⟨.reverse,⟨[3,2,1,0,5,4],[1,0,4,2,3,6,5],[1,0,3,4,2,6,5]⟩,row4468_addresses,by decide +kernel,by decide +kernel,Transfer.checked_windows ?_⟩
  have h := (Transfer.window_join (Transfer.window_join row4468_window0 row4468_window1) row4468_window2)
  rw [row4468_length]
  exact h

theorem row4470 : Transfer.Receipt (stencil GateBits.models[3]! 2364) (stencil GateBits.models[3]! 4470)
    beta1betaModes.m2364.bad beta1betaModes.m4470.bad :=
  ⟨.reverse,⟨[3,2,1,0,5,4],[1,0,2,3,5,4],[1,0,2,3,5,4]⟩,(wordBlock 4 12 0x452301ba9867).toArray,
    by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem row4474 : Transfer.Receipt (stencil GateBits.models[3]! 2394) (stencil GateBits.models[3]! 4474)
    beta1betaModes.m2394.bad beta1betaModes.m4474.bad :=
  ⟨.reverse,⟨[3,2,1,0,5,4],[1,0,3,2,5,4],[1,0,3,2,5,4]⟩,(wordBlock 5 30 0x41039ac5a928398851f79ade3379da957ca11).toArray,
    by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem row4476 : Transfer.Receipt (stencil GateBits.models[3]! 2370) (stencil GateBits.models[3]! 4476)
    beta1betaModes.m2370.bad beta1betaModes.m4476.bad :=
  ⟨.reverse,⟨[3,2,1,0,5,4],[1,0,2,3,5,4],[1,0,2,3,5,4]⟩,(wordBlock 6 36 0x8101351148d38f40b30724a2031461238a181e7dd69971b5565d8).toArray,
    by decide +kernel,by decide +kernel,by decide +kernel⟩

end Seven.GateSheet.beta1betaTransfers154
