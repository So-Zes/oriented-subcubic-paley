module

public import Draft.Core.GateRowsData.beta1betaModesPart0
public import Draft.Core.GateRowsData.beta1betaModesPart1
public import Draft.Core.GateRowsData.beta1betaModesPart2
public import Draft.Core.GateRowsData.beta1betaModesPart3
public import Draft.Core.GateTransferReceipt

@[expose] public section

/-! # Rule maps and permuted exception indices on the printed elementary gate -/

namespace Seven.GateSheet.beta1betaTransfers93

open GateBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def row3030_addresses : Array Nat := (wordBlock 9 60 0x5429144a35329d569a4da753c9f502552c974ca4d28984e239228d4923d2151a953ea14ea6536974aa45268b44a1d1a8f3f9f502834299cda65379a4d6713c9ccea773d ++
      wordBlock 9 60 0x75bb1dcf06d36dbadc70b89c6e46bb2d94cd67b39a6d469355acd068b3178c96032176b95d3158ebd5fb0982c36231968be57ac560b259ad56cb75c2a952ad562b942a5 ++
      wordBlock 9 60 0x8d4663d1d8fc6e39188bc5a2b138a446250f8843a01067ebf9ff0c80c0e090884c2a170d813ddf10583be5f4f37a3d5ecfb7e395e2de6fb81dee66c365e4ed73ba1d2ea ++
      wordBlock 9 60 0x1e8d870391f0e828130f07442200c87c12100d0881a0c0703c46110902816150b06c38180b8000202018100a0603822612e97cc6572c96c924b2a934a64f2891c824322 ++
      wordBlock 9 60 0x3018ca8552b958ce682c164ca5d2f198b45131190a0532917c9c4f24128924c259348a462010c883f209088e32180dc6a3b168b06634140a45c3c150ac4a2413898622f ++
      wordBlock 9 39 0x2090a8643a21128a45a30fc7f3e201027d41a10da6e359b0e071379ece8753b1e0ee793d1c8e66a34970b661).toArray

theorem row3030_length : List.length beta1betaModes.m2518.bad = 339 := by decide +kernel

theorem row3030_window0 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 2518).kinds (stencil GateBits.models[3]! 3030).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2518.bad beta1betaModes.m3030.bad row3030_addresses 0 100 = true := by decide +kernel

theorem row3030_window1 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 2518).kinds (stencil GateBits.models[3]! 3030).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2518.bad beta1betaModes.m3030.bad row3030_addresses 100 100 = true := by decide +kernel

theorem row3030_window2 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 2518).kinds (stencil GateBits.models[3]! 3030).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2518.bad beta1betaModes.m3030.bad row3030_addresses 200 87 = true := by decide +kernel

theorem row3030_window3 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 2518).kinds (stencil GateBits.models[3]! 3030).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2518.bad beta1betaModes.m3030.bad row3030_addresses 287 52 = true := by decide +kernel

theorem row3030 : Transfer.Receipt (stencil GateBits.models[3]! 2518) (stencil GateBits.models[3]! 3030)
    beta1betaModes.m2518.bad beta1betaModes.m3030.bad := by
  refine ⟨.reverse,⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩,row3030_addresses,by decide +kernel,by decide +kernel,Transfer.checked_windows ?_⟩
  have h := (Transfer.window_join (Transfer.window_join (Transfer.window_join row3030_window0 row3030_window1) row3030_window2) row3030_window3)
  rw [row3030_length]
  exact h

theorem row3033 : Transfer.Receipt (stencil GateBits.models[3]! 2521) (stencil GateBits.models[3]! 3033)
    beta1betaModes.m2521.bad beta1betaModes.m3033.bad :=
  ⟨.reverse,⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩,(wordBlock 4 12 0x543102ba9876).toArray,
    by decide +kernel,by decide +kernel,by decide +kernel⟩

end Seven.GateSheet.beta1betaTransfers93
