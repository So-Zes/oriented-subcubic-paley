module

public import Draft.Core.GateRowsData.alpha1betaModesPart1
public import Draft.Core.GateRowsData.alpha1betaModesPart3
public import Draft.Core.GateRowsData.alpha1betaModesPart4
public import Draft.Core.GateRowsData.alpha1betaModesPart5
public import Draft.Core.GateRowsData.alpha1betaModesPart6
public import Draft.Core.GateRowsData.beta1betaModesPart1
public import Draft.Core.GateRowsData.beta1betaModesPart2
public import Draft.Core.GateRowsData.beta1betaModesPart3
public import Draft.Core.GateRowsData.beta1betaModesPart4
public import Draft.Core.GateTransferReceipt

@[expose] public section

/-! # Rule maps and permuted exception indices on the printed elementary gate -/

namespace Seven.GateSheet.beta1betaTransfers2

open GateBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem row146 : Transfer.Receipt (stencil GateBits.models[10]! 835) (stencil GateBits.models[3]! 146)
    (alpha1betaModes.m835.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 835).kinds)) beta1betaModes.m146.bad :=
  ⟨.restore ⟨2,5,3,1⟩,⟨[3,2,0,1,4,0],[0,4,2,1,3,5],[0,3,2,4,1,5]⟩,([]).toArray,
    by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem row148 : Transfer.Receipt (stencil GateBits.models[10]! 859) (stencil GateBits.models[3]! 148)
    (alpha1betaModes.m859.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 859).kinds)) beta1betaModes.m148.bad :=
  ⟨.restore ⟨2,5,3,1⟩,⟨[3,2,0,1,4,0],[0,5,2,4,1,3,6],[0,4,2,5,3,1,6]⟩,(wordBlock 6 48 0x48e6dc75e7e06813400872e39259a7a2244a3041aaaecb6ebe90c54cf6152215995d0509).toArray,
    by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem row150 : Transfer.Receipt (stencil GateBits.models[10]! 883) (stencil GateBits.models[3]! 150)
    (alpha1betaModes.m883.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 883).kinds)) beta1betaModes.m150.bad :=
  ⟨.restore ⟨2,5,3,1⟩,⟨[3,2,0,1,4,0],[0,4,3,1,2,5],[0,3,4,2,1,5]⟩,(wordBlock 3 6 0x13941).toArray,
    by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem row154 : Transfer.Receipt (stencil GateBits.models[10]! 833) (stencil GateBits.models[3]! 154)
    (alpha1betaModes.m833.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 833).kinds)) beta1betaModes.m154.bad :=
  ⟨.restore ⟨2,5,3,1⟩,⟨[3,2,0,1,4,0],[0,4,2,1,3,5],[0,3,2,4,1,5]⟩,(wordBlock 3 6 0x102ec).toArray,
    by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem row156 : Transfer.Receipt (stencil GateBits.models[10]! 857) (stencil GateBits.models[3]! 156)
    (alpha1betaModes.m857.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 857).kinds)) beta1betaModes.m156.bad :=
  ⟨.restore ⟨2,5,3,1⟩,⟨[3,2,0,1,4,0],[0,4,3,1,2,5],[0,3,4,2,1,5]⟩,(wordBlock 7 60 0x6b012d006ca231a702080a191240e312934c0552032a078e207889f2468a96525c4a130addb97ad9d337f058b064e1ab46ef1f40 ++
      wordBlock 7 6 0x170b5e28ea7).toArray,
    by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem row176 : Transfer.Receipt (stencil GateBits.models[10]! 1573) (stencil GateBits.models[3]! 176)
    (alpha1betaModes.m1573.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1573).kinds)) beta1betaModes.m176.bad :=
  ⟨.restore ⟨2,5,3,1⟩,⟨[3,2,0,1,4,0],[0,4,2,3,1,5],[0,4,2,3,1,5]⟩,(wordBlock 6 39 0x214f58c40d5c025a7dd3811917a09662231147132db5629190d81d22a1).toArray,
    by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem row178 : Transfer.Receipt (stencil GateBits.models[10]! 1597) (stencil GateBits.models[3]! 178)
    (alpha1betaModes.m1597.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1597).kinds)) beta1betaModes.m178.bad :=
  ⟨.restore ⟨2,5,3,1⟩,⟨[3,2,0,1,4,0],[0,4,2,3,1,5],[0,4,2,3,1,5]⟩,(wordBlock 6 48 0x1566584d239c55405ab4741fa03b84bc04629cc90d96628b7a122a26bb231978026e93dd).toArray,
    by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem row184 : Transfer.Receipt (stencil GateBits.models[10]! 1571) (stencil GateBits.models[3]! 184)
    (alpha1betaModes.m1571.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1571).kinds)) beta1betaModes.m184.bad :=
  ⟨.restore ⟨2,5,3,1⟩,⟨[3,2,0,1,4,0],[0,4,2,3,1,5],[0,4,2,3,1,5]⟩,(wordBlock 6 48 0x4956608a5a90c72d772a76b7de10c62814d65b82c86d8e218e3d0b91bd349a024225527).toArray,
    by decide +kernel,by decide +kernel,by decide +kernel⟩

def row194_addresses : Array Nat := (wordBlock 8 60 0x527154553565728a6c232224567b445721047c8611806139123a818e672a17832c2d1a3b848f6f3270360d0c7f0e5e87255f0b05888d4513682e6a6b ++
      wordBlock 8 60 0x6610478215194c765b4d5c777d3d78505d797e1d1e85403f7342378b3841027a8c0a60484a164b084e64515303437449296e5928626d8963754f6931 ++
      wordBlock 8 24 0x60f58145a181b2f1c1f0009264607272b3c30333e340120).toArray

theorem row194_length : List.length (alpha1betaModes.m1581.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1581).kinds)) = 144 := by decide +kernel

theorem row194_window0 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,4,1,3,2,5],[0,2,4,3,1,5]⟩ (stencil GateBits.models[10]! 1581).kinds (stencil GateBits.models[3]! 194).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1581.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1581).kinds)) beta1betaModes.m194.bad row194_addresses 0 100 = true := by decide +kernel

theorem row194_window1 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,4,1,3,2,5],[0,2,4,3,1,5]⟩ (stencil GateBits.models[10]! 1581).kinds (stencil GateBits.models[3]! 194).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1581.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1581).kinds)) beta1betaModes.m194.bad row194_addresses 100 44 = true := by decide +kernel

theorem row194 : Transfer.Receipt (stencil GateBits.models[10]! 1581) (stencil GateBits.models[3]! 194)
    (alpha1betaModes.m1581.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1581).kinds)) beta1betaModes.m194.bad := by
  refine ⟨.restore ⟨2,5,3,1⟩,⟨[3,2,0,1,4,0],[0,4,1,3,2,5],[0,2,4,3,1,5]⟩,row194_addresses,by decide +kernel,by decide +kernel,Transfer.checked_windows ?_⟩
  have h := (Transfer.window_join row194_window0 row194_window1)
  rw [row194_length]
  exact h

end Seven.GateSheet.beta1betaTransfers2
