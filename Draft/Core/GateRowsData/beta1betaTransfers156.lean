module

public import Draft.Core.GateRowsData.beta1betaModesPart0
public import Draft.Core.GateRowsData.beta1betaModesPart1
public import Draft.Core.GateRowsData.beta1betaModesPart2
public import Draft.Core.GateRowsData.beta1betaModesPart3
public import Draft.Core.GateRowsData.beta1betaModesPart4
public import Draft.Core.GateTransferReceipt

@[expose] public section

/-! # Rule maps and permuted exception indices on the printed elementary gate -/

namespace Seven.GateSheet.beta1betaTransfers156

open GateBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem row4566 : Transfer.Receipt (stencil GateBits.models[3]! 4540) (stencil GateBits.models[3]! 4566)
    beta1betaModes.m4540.bad beta1betaModes.m4566.bad :=
  ⟨.reverse,⟨[3,2,1,0,5,4],[1,0,3,2,5,4],[1,0,3,2,5,4]⟩,(wordBlock 4 12 0xba9102345678).toArray,
    by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem row4572 : Transfer.Receipt (stencil GateBits.models[3]! 4546) (stencil GateBits.models[3]! 4572)
    beta1betaModes.m4546.bad beta1betaModes.m4572.bad :=
  ⟨.reverse,⟨[3,2,1,0,5,4],[1,0,3,2,5,4],[1,0,3,2,5,4]⟩,(wordBlock 6 45 0x27966a298a08648de7da6d975c5d85561082511872cd0c53d301204e28251032caea).toArray,
    by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem row4622 : Transfer.Receipt (stencil GateBits.models[3]! 948) (stencil GateBits.models[3]! 4622)
    beta1betaModes.m948.bad beta1betaModes.m4622.bad :=
  ⟨.reverse,⟨[3,2,1,0,5,4],[1,0,3,2,5,4],[1,0,3,2,5,4]⟩,(wordBlock 5 30 0xe8298821841de5f16de7558468f94d4b4b98d).toArray,
    by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem row4624 : Transfer.Receipt (stencil GateBits.models[3]! 924) (stencil GateBits.models[3]! 4624)
    beta1betaModes.m924.bad beta1betaModes.m4624.bad :=
  ⟨.reverse,⟨[3,2,1,0,5,4],[1,0,3,2,5,4],[1,0,3,2,5,4]⟩,([]).toArray,
    by decide +kernel,by decide +kernel,by decide +kernel⟩

def row4628_addresses : Array Nat := (wordBlock 8 60 0x4e505243454a4c494830353a2a3b3134363c2b2e2f39413f3338402d32373d2c3e191a222612171b2123271316181d2428141e252915201f1c0f1110 ++
      wordBlock 8 60 0x8a8c7c7e808284898b87887a6b6e727476786d7b6c71737577796f706268545a5f606167535758595d656a565c5e666369555b644d4f514244474b46 ++
      wordBlock 8 21 0xe0d0c090a0b060708030504020001857d7f818386).toArray

theorem row4628_length : List.length beta1betaModes.m954.bad = 141 := by decide +kernel

theorem row4628_window0 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,5,4],[1,0,3,2,5,4]⟩ (stencil GateBits.models[3]! 954).kinds (stencil GateBits.models[3]! 4628).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m954.bad beta1betaModes.m4628.bad row4628_addresses 0 100 = true := by decide +kernel

theorem row4628_window1 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,5,4],[1,0,3,2,5,4]⟩ (stencil GateBits.models[3]! 954).kinds (stencil GateBits.models[3]! 4628).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m954.bad beta1betaModes.m4628.bad row4628_addresses 100 41 = true := by decide +kernel

theorem row4628 : Transfer.Receipt (stencil GateBits.models[3]! 954) (stencil GateBits.models[3]! 4628)
    beta1betaModes.m954.bad beta1betaModes.m4628.bad := by
  refine ⟨.reverse,⟨[3,2,1,0,5,4],[1,0,3,2,5,4],[1,0,3,2,5,4]⟩,row4628_addresses,by decide +kernel,by decide +kernel,Transfer.checked_windows ?_⟩
  have h := (Transfer.window_join row4628_window0 row4628_window1)
  rw [row4628_length]
  exact h

theorem row4630 : Transfer.Receipt (stencil GateBits.models[3]! 930) (stencil GateBits.models[3]! 4630)
    beta1betaModes.m930.bad beta1betaModes.m4630.bad :=
  ⟨.reverse,⟨[3,2,1,0,5,4],[1,0,4,2,3,6,5],[1,0,3,4,2,6,5]⟩,(wordBlock 7 60 0xbd7f365a342acfa7529438909fbe97265468b36747910604c5cbd6b66ae983862d1cb364f1eb776810a44e891aa5078fa55699629 ++
      wordBlock 7 57 0x1c3a68d983258b942a4898f204470d16286090c1c403081400105c77f0e9bb9f2d79f66dd3ab45db772bd8c7830dac55ace4).toArray,
    by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem row4632 : Transfer.Receipt (stencil GateBits.models[3]! 906) (stencil GateBits.models[3]! 4632)
    beta1betaModes.m906.bad beta1betaModes.m4632.bad :=
  ⟨.reverse,⟨[3,2,1,0,5,4],[1,0,2,3,5,4],[1,0,2,3,5,4]⟩,(wordBlock 4 15 0x210edbca9687345).toArray,
    by decide +kernel,by decide +kernel,by decide +kernel⟩

def row4636_addresses : Array Nat := (wordBlock 8 60 0x4b4c4d323f402f333e34364241352a2c3031442d433b3c3d37382b392e3a29221c232425261d20211e27281b1f150c18190d130e1a11121416170f10 ++
      wordBlock 8 60 0x7e77797a767c8386877f81826f70717b7273807475685f676b6c54585a5b5d5e556d6e56596a696660576162635c6465485152534f45464a4e504749 ++
      wordBlock 8 18 0xb0a08090607000102030405887d89788485).toArray

theorem row4636_length : List.length beta1betaModes.m936.bad = 138 := by decide +kernel

theorem row4636_window0 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,5,4],[1,0,3,2,5,4]⟩ (stencil GateBits.models[3]! 936).kinds (stencil GateBits.models[3]! 4636).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m936.bad beta1betaModes.m4636.bad row4636_addresses 0 100 = true := by decide +kernel

theorem row4636_window1 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,5,4],[1,0,3,2,5,4]⟩ (stencil GateBits.models[3]! 936).kinds (stencil GateBits.models[3]! 4636).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m936.bad beta1betaModes.m4636.bad row4636_addresses 100 38 = true := by decide +kernel

theorem row4636 : Transfer.Receipt (stencil GateBits.models[3]! 936) (stencil GateBits.models[3]! 4636)
    beta1betaModes.m936.bad beta1betaModes.m4636.bad := by
  refine ⟨.reverse,⟨[3,2,1,0,5,4],[1,0,3,2,5,4],[1,0,3,2,5,4]⟩,row4636_addresses,by decide +kernel,by decide +kernel,Transfer.checked_windows ?_⟩
  have h := (Transfer.window_join row4636_window0 row4636_window1)
  rw [row4636_length]
  exact h

theorem row4638 : Transfer.Receipt (stencil GateBits.models[3]! 912) (stencil GateBits.models[3]! 4638)
    beta1betaModes.m912.bad beta1betaModes.m4638.bad :=
  ⟨.reverse,⟨[3,2,1,0,5,4],[1,0,2,3,5,4],[1,0,2,3,5,4]⟩,(wordBlock 7 60 0x243070f203458a10243850c0c200020a0bf810a1c476e5d3d7cf1a3770d5b2f60b98b266a55ac5aa92264ea129c3678ea03e891a1 ++
      wordBlock 7 9 0x19345cc16224ca15).toArray,
    by decide +kernel,by decide +kernel,by decide +kernel⟩

end Seven.GateSheet.beta1betaTransfers156
