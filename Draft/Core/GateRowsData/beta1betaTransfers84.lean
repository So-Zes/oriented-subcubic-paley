module

public import Draft.Core.GateRowsData.beta1betaModesPart0
public import Draft.Core.GateRowsData.beta1betaModesPart2
public import Draft.Core.GateTransferReceipt

@[expose] public section

/-! # Rule maps and permuted exception indices on the printed elementary gate -/

namespace Seven.GateSheet.beta1betaTransfers84

open GateBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def row3007_addresses : Array Nat := (wordBlock 9 60 0xaa5569b4e9acda6f389ccc2633299cd2853c9ecfa7f40a0cea772f974b647208fc8645258f46a371c8ec9e512a94cae5926924662f188b4522b0e89442170d88c321f13 ++
      wordBlock 9 60 0x4825d2c8643a0504894221506883c9fd00783d9f0fa7e3d190c065361d0d069381d4c26d38988ec6a371ace4663998cde673bd22934aa5d328744a2d1a8f4fa8546a553 ++
      wordBlock 9 60 0x603359ccf68b41a6cc652e172ba5daf17ab1592cd68b55b2dd7ebe552ad58ad5728d48a252a9d4ca854abd609950285349c4ea6d3c9f48a4926954a22d188a4c2391a8f ++
      wordBlock 9 60 0x82c0a03047b3e9e4f37abd1e0f176bb9defd7f401fef97dbf1eef875ba9d0e976375c4da6cb71b6df6bb61a8d56b385c6e57239dcce06f3158cc764b21a4cb60b0986c4 ++
      wordBlock 9 60 0x240dc7847158b0622d170bc601514058361c128904c270f06434141088044230f8a42e18150741c0d09840220f0901c0c0c04828100b0201400010100e13088341e1503 ++
      wordBlock 9 42 0x94582c968b65c25950aa5d2b130924d27140a2522997c9e572f0cc7432208e48642221148c341d8d46c381e8f8803f).toArray

theorem row3007_length : List.length beta1betaModes.m2547.bad = 342 := by decide +kernel

theorem row3007_window0 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 2547).kinds (stencil GateBits.models[3]! 3007).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2547.bad beta1betaModes.m3007.bad row3007_addresses 0 100 = true := by decide +kernel

theorem row3007_window1 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 2547).kinds (stencil GateBits.models[3]! 3007).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2547.bad beta1betaModes.m3007.bad row3007_addresses 100 100 = true := by decide +kernel

theorem row3007_window2 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 2547).kinds (stencil GateBits.models[3]! 3007).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2547.bad beta1betaModes.m3007.bad row3007_addresses 200 87 = true := by decide +kernel

theorem row3007_window3 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 2547).kinds (stencil GateBits.models[3]! 3007).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2547.bad beta1betaModes.m3007.bad row3007_addresses 287 55 = true := by decide +kernel

theorem row3007 : Transfer.Receipt (stencil GateBits.models[3]! 2547) (stencil GateBits.models[3]! 3007)
    beta1betaModes.m2547.bad beta1betaModes.m3007.bad := by
  refine ⟨.reverse,⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩,row3007_addresses,by decide +kernel,by decide +kernel,Transfer.checked_windows ?_⟩
  have h := (Transfer.window_join (Transfer.window_join (Transfer.window_join row3007_window0 row3007_window1) row3007_window2) row3007_window3)
  rw [row3007_length]
  exact h

end Seven.GateSheet.beta1betaTransfers84
