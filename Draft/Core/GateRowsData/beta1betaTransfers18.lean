module

public import Draft.Core.GateRowsData.alpha1betaModesPart1
public import Draft.Core.GateRowsData.beta1betaModesPart4
public import Draft.Core.GateTransferReceipt

@[expose] public section

/-! # Rule maps and permuted exception indices on the printed elementary gate -/

namespace Seven.GateSheet.beta1betaTransfers18

open GateBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def row380_addresses : Array Nat := (wordBlock 9 60 0xa43524523af35e4925a94caf927b04a5c72ab8562b35ab4cb6d6d1964bae906c44c2eed898d4eab336dd8694df9a4d69937a85cae373ade19ab78bd3731ae0b2d129d67 ++
      wordBlock 9 60 0x695d6d90884d51b50ac642dbd4b8638a1b6f876028d82c0ba5d4d3bb61ddad6bce2dd98a77499e0ef8dca2ad64793c6af43a13a1cce78f5a27af789cf2d52068616a321 ++
      wordBlock 9 60 0xbddb9fcfda0d0200e1b35f9ff7d7abcde902a2ce5c90f9c4519f5cc1c565f498bc5a7f3e8c469bb63c7466c5019b536ff1d8e44a211195d3e76e57b4ea3f5d826128f05 ++
      wordBlock 9 60 0x5d14172075d860728b2c164ec0b6382410c605031423c51081403f078354610142c0807e07290281130a5c56bd090b102135f00802007c40df2eb83db712fb7d3f1b35f ++
      wordBlock 9 60 0x1f330fa6b209148c8543264ca0443a685c2f5399156175c15832740d15d3e750f07c4a265709c92af668a8c0a5400b4946902aa164b30a859226854aa98830618198a4d ++
      wordBlock 9 60 0x4a14ccc954e168ce5b4b328b85d221897e83259311c8f2400d20c1612108e923724cde702a1553abc65978fe5f31ac51036352256e351ba293c380e8ed90781e9f04624 ++
      wordBlock 9 39 0x2d15871391cd5a1b3b8704222648a54c98188c96a9b1d2311a793d1ed9c424110d8033271b0684f5b1b4a252).toArray

theorem row380_length : List.length (alpha1betaModes.m1077.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1077).kinds)) = 399 := by decide +kernel

theorem row380_window0 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,3,1,2,5,4],[0,2,3,1,5,4]⟩ (stencil GateBits.models[10]! 1077).kinds (stencil GateBits.models[3]! 380).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1077.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1077).kinds)) beta1betaModes.m380.bad row380_addresses 0 100 = true := by decide +kernel

theorem row380_window1 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,3,1,2,5,4],[0,2,3,1,5,4]⟩ (stencil GateBits.models[10]! 1077).kinds (stencil GateBits.models[3]! 380).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1077.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1077).kinds)) beta1betaModes.m380.bad row380_addresses 100 100 = true := by decide +kernel

theorem row380_window2 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,3,1,2,5,4],[0,2,3,1,5,4]⟩ (stencil GateBits.models[10]! 1077).kinds (stencil GateBits.models[3]! 380).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1077.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1077).kinds)) beta1betaModes.m380.bad row380_addresses 200 87 = true := by decide +kernel

theorem row380_window3 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,3,1,2,5,4],[0,2,3,1,5,4]⟩ (stencil GateBits.models[10]! 1077).kinds (stencil GateBits.models[3]! 380).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1077.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1077).kinds)) beta1betaModes.m380.bad row380_addresses 287 70 = true := by decide +kernel

theorem row380_window4 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,3,1,2,5,4],[0,2,3,1,5,4]⟩ (stencil GateBits.models[10]! 1077).kinds (stencil GateBits.models[3]! 380).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1077.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1077).kinds)) beta1betaModes.m380.bad row380_addresses 357 42 = true := by decide +kernel

theorem row380 : Transfer.Receipt (stencil GateBits.models[10]! 1077) (stencil GateBits.models[3]! 380)
    (alpha1betaModes.m1077.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1077).kinds)) beta1betaModes.m380.bad := by
  refine ⟨.restore ⟨2,5,3,1⟩,⟨[3,2,0,1,4,0],[0,3,1,2,5,4],[0,2,3,1,5,4]⟩,row380_addresses,by decide +kernel,by decide +kernel,Transfer.checked_windows ?_⟩
  have h := (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join row380_window0 row380_window1) row380_window2) row380_window3) row380_window4)
  rw [row380_length]
  exact h

end Seven.GateSheet.beta1betaTransfers18
