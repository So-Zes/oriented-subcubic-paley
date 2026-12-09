module

public import Draft.Core.GateRowsData.beta1betaModesPart2
public import Draft.Core.GateTransferReceipt

@[expose] public section

/-! # Rule maps and permuted exception indices on the printed elementary gate -/

namespace Seven.GateSheet.beta1betaTransfers90

open GateBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def row3025_addresses : Array Nat := (wordBlock 9 60 0x381d0d669389d8ee6c391a8ea73371bcda673419a2d178c46e391a8cc521f1088c4e251586c3a170683c22130c854120b0281bcdf0fd7f3fe03007cbe9f8fb7a3d5eef6 ++
      wordBlock 9 60 0x562b55caf53aa56ab45b2dd62a8582894a984d2853ea0522753c9b51a654c9c45a4d148d472411e894425528974b2452487461f4f07a40a090684429ed0c7f401e4fc7c ++
      wordBlock 9 60 0x75bc9daee77bc1cce17138dcae4743a5cedd6f37dc0db6b371b0d76d365a8d568345a6d2663359ece64b2996bb5e30d72ba623158cc7643097abe5fb0170c159aa956b2 ++
      wordBlock 9 60 0x170d05a2c1b0d47037178c86031198643826138a03e290f06c402515888422411874541a0601810130a0542c0b0905c1c0d0803c1218050440e0001010020501bc5d8ea ++
      wordBlock 9 45 0x5a30174bc592d970be613118cc86526140aa562c1389a4f28948a6542b8e4784a2591c7c3f231048043211247644228f4903a).toArray

theorem row3025_length : List.length beta1betaModes.m2539.bad = 285 := by decide +kernel

theorem row3025_window0 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 2539).kinds (stencil GateBits.models[3]! 3025).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2539.bad beta1betaModes.m3025.bad row3025_addresses 0 100 = true := by decide +kernel

theorem row3025_window1 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 2539).kinds (stencil GateBits.models[3]! 3025).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2539.bad beta1betaModes.m3025.bad row3025_addresses 100 100 = true := by decide +kernel

theorem row3025_window2 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 2539).kinds (stencil GateBits.models[3]! 3025).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2539.bad beta1betaModes.m3025.bad row3025_addresses 200 85 = true := by decide +kernel

theorem row3025 : Transfer.Receipt (stencil GateBits.models[3]! 2539) (stencil GateBits.models[3]! 3025)
    beta1betaModes.m2539.bad beta1betaModes.m3025.bad := by
  refine ⟨.reverse,⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩,row3025_addresses,by decide +kernel,by decide +kernel,Transfer.checked_windows ?_⟩
  have h := (Transfer.window_join (Transfer.window_join row3025_window0 row3025_window1) row3025_window2)
  rw [row3025_length]
  exact h

end Seven.GateSheet.beta1betaTransfers90
