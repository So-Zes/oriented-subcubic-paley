module

public import Draft.Core.GateRowsData.WideTransfer3x116Join
public import Draft.Core.GateRowsData.alpha1betaModesPart1
public import Draft.Core.GateRowsData.alpha1betaModesPart4
public import Draft.Core.GateRowsData.alpha1betaModesPart5
public import Draft.Core.GateRowsData.alpha1betaModesPart6
public import Draft.Core.GateRowsData.beta1betaModesPart2
public import Draft.Core.GateRowsData.beta1betaModesPart3
public import Draft.Core.GateRowsData.beta1betaModesPart4
public import Draft.Core.GateTransferReceipt

@[expose] public section

/-! # Rule maps and permuted exception indices on the printed elementary gate -/

namespace Seven.GateSheet.beta1betaTransfers1

open GateBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem row116 : Transfer.Receipt (stencil GateBits.models[10]! 879) (stencil GateBits.models[3]! 116)
    (alpha1betaModes.m879.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 879).kinds)) beta1betaModes.m116.bad :=
  ⟨.restore ⟨2,5,3,1⟩,⟨[3,2,0,1,4,0],[0,4,1,3,2,5],[0,2,4,3,1,5]⟩,(wordBlock 7 60 0x298d9c3c810bf809d4aa56d5e28844c4ba3e35194042858c1c3cb177af8c196f0cac606b57b064cc205891430882883c758008a4 ++
      wordBlock 7 12 0x3475c3b68949395cc4836).toArray,
    by decide +kernel,by decide +kernel,WideTransfer3x116.checked⟩

theorem row121 : Transfer.Receipt (stencil GateBits.models[10]! 850) (stencil GateBits.models[3]! 121)
    (alpha1betaModes.m850.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 850).kinds)) beta1betaModes.m121.bad :=
  ⟨.restore ⟨2,5,3,1⟩,⟨[3,2,0,1,4,0],[0,5,2,4,1,3,6],[0,4,2,5,3,1,6]⟩,(wordBlock 4 12 0x391682574a0b).toArray,
    by decide +kernel,by decide +kernel,by decide +kernel⟩

def row122_addresses : Array Nat := (wordBlock 7 60 0x50ad16de2b153d347353798eb82706322c827b8281125dc393634388a2b572f6054b591c3c81166d2f9d3c7d074ebe7b77e5cfc7a ++
      wordBlock 7 60 0xab13231ac1a953a96d4e6304ae670852bd8b5a1fbc32fa041850dde96b2f0a1c5ac16c6576f609c2e3c995367d08d977a34895336 ++
      wordBlock 7 3 0x2b180).toArray

theorem row122_length : List.length (alpha1betaModes.m853.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 853).kinds)) = 123 := by decide +kernel

theorem row122_window0 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,5,2,4,1,3,6],[0,4,2,5,3,1,6]⟩ (stencil GateBits.models[10]! 853).kinds (stencil GateBits.models[3]! 122).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m853.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 853).kinds)) beta1betaModes.m122.bad row122_addresses 0 100 = true := by decide +kernel

theorem row122_window1 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,5,2,4,1,3,6],[0,4,2,5,3,1,6]⟩ (stencil GateBits.models[10]! 853).kinds (stencil GateBits.models[3]! 122).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m853.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 853).kinds)) beta1betaModes.m122.bad row122_addresses 100 23 = true := by decide +kernel

theorem row122 : Transfer.Receipt (stencil GateBits.models[10]! 853) (stencil GateBits.models[3]! 122)
    (alpha1betaModes.m853.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 853).kinds)) beta1betaModes.m122.bad := by
  refine ⟨.restore ⟨2,5,3,1⟩,⟨[3,2,0,1,4,0],[0,5,2,4,1,3,6],[0,4,2,5,3,1,6]⟩,row122_addresses,by decide +kernel,by decide +kernel,Transfer.checked_windows ?_⟩
  have h := (Transfer.window_join row122_window0 row122_window1)
  rw [row122_length]
  exact h

theorem row124 : Transfer.Receipt (stencil GateBits.models[10]! 877) (stencil GateBits.models[3]! 124)
    (alpha1betaModes.m877.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 877).kinds)) beta1betaModes.m124.bad :=
  ⟨.restore ⟨2,5,3,1⟩,⟨[3,2,0,1,4,0],[0,5,2,4,1,3,6],[0,4,2,5,3,1,6]⟩,(wordBlock 7 60 0x4c00b9b58b9f48932a5cc9b1d5aa34c57b26008e8d08143033c7d0211e4088e0e2048a46912a2244ca15a752ad29f428ceaf62cd6 ++
      wordBlock 7 30 0x1fb470e5d3b78f5b8c38a0c196a59b0116b53c1850e2458d019a9).toArray,
    by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem row128 : Transfer.Receipt (stencil GateBits.models[10]! 827) (stencil GateBits.models[3]! 128)
    (alpha1betaModes.m827.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 827).kinds)) beta1betaModes.m128.bad :=
  ⟨.restore ⟨2,5,3,1⟩,⟨[3,2,0,1,4,0],[0,4,2,1,3,5],[0,3,2,4,1,5]⟩,([]).toArray,
    by decide +kernel,by decide +kernel,by decide +kernel⟩

def row130_addresses : Array Nat := (wordBlock 8 60 0x3c414f09350a3d50173e3f30333438406f7744705625390c3a010e146b054d060f10795d185e710b4b071160126c311345464a4c0d027c7d7e7f7b80 ++
      wordBlock 8 60 0x757651525b5c214247786348495758595a274e281619291d1f2a2d5f2220232b53682e54621e03242c61432600042f3269646566677236376d6e6a3b ++
      wordBlock 8 9 0x8151a551b1c7a7374).toArray

theorem row130_length : List.length (alpha1betaModes.m851.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 851).kinds)) = 129 := by decide +kernel

theorem row130_window0 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,5,2,4,1,3,6],[0,4,2,5,3,1,6]⟩ (stencil GateBits.models[10]! 851).kinds (stencil GateBits.models[3]! 130).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m851.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 851).kinds)) beta1betaModes.m130.bad row130_addresses 0 100 = true := by decide +kernel

theorem row130_window1 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,5,2,4,1,3,6],[0,4,2,5,3,1,6]⟩ (stencil GateBits.models[10]! 851).kinds (stencil GateBits.models[3]! 130).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m851.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 851).kinds)) beta1betaModes.m130.bad row130_addresses 100 29 = true := by decide +kernel

theorem row130 : Transfer.Receipt (stencil GateBits.models[10]! 851) (stencil GateBits.models[3]! 130)
    (alpha1betaModes.m851.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 851).kinds)) beta1betaModes.m130.bad := by
  refine ⟨.restore ⟨2,5,3,1⟩,⟨[3,2,0,1,4,0],[0,5,2,4,1,3,6],[0,4,2,5,3,1,6]⟩,row130_addresses,by decide +kernel,by decide +kernel,Transfer.checked_windows ?_⟩
  have h := (Transfer.window_join row130_window0 row130_window1)
  rw [row130_length]
  exact h

theorem row132 : Transfer.Receipt (stencil GateBits.models[10]! 875) (stencil GateBits.models[3]! 132)
    (alpha1betaModes.m875.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 875).kinds)) beta1betaModes.m132.bad :=
  ⟨.restore ⟨2,5,3,1⟩,⟨[3,2,0,1,4,0],[0,4,3,1,2,5],[0,3,4,2,1,5]⟩,(wordBlock 3 6 0xc0d5).toArray,
    by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem row140 : Transfer.Receipt (stencil GateBits.models[10]! 861) (stencil GateBits.models[3]! 140)
    (alpha1betaModes.m861.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 861).kinds)) beta1betaModes.m140.bad :=
  ⟨.restore ⟨2,5,3,1⟩,⟨[3,2,0,1,4,0],[0,4,1,3,2,5],[0,2,4,3,1,5]⟩,(wordBlock 2 3 0x18).toArray,
    by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem row142 : Transfer.Receipt (stencil GateBits.models[10]! 885) (stencil GateBits.models[3]! 142)
    (alpha1betaModes.m885.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 885).kinds)) beta1betaModes.m142.bad :=
  ⟨.restore ⟨2,5,3,1⟩,⟨[3,2,0,1,4,0],[0,4,1,3,2,5],[0,2,4,3,1,5]⟩,(wordBlock 4 12 0x340256781ba9).toArray,
    by decide +kernel,by decide +kernel,by decide +kernel⟩

end Seven.GateSheet.beta1betaTransfers1
