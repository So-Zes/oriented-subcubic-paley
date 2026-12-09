module

public import Draft.Core.GateRowsData.alpha1betaModesPart1
public import Draft.Core.GateRowsData.alpha1betaModesPart3
public import Draft.Core.GateRowsData.alpha1betaModesPart5
public import Draft.Core.GateRowsData.alpha1betaModesPart6
public import Draft.Core.GateRowsData.beta1betaModesPart1
public import Draft.Core.GateRowsData.beta1betaModesPart2
public import Draft.Core.GateRowsData.beta1betaModesPart3
public import Draft.Core.GateRowsData.beta1betaModesPart4
public import Draft.Core.GateTransferReceipt

@[expose] public section

/-! # Rule maps and permuted exception indices on the printed elementary gate -/

namespace Seven.GateSheet.beta1betaTransfers34

open GateBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def row534_addresses : Array Nat := (wordBlock 8 60 0x78acaf5f88b6877ab949ba9d11ad7cbbbc2d0ea97f3410ab14be2a35746f80367b3fcecf13bd4c1c421ad15e7d4d1d4e622115bf4a2cc2b29fa4b8ca ++
      wordBlock 8 60 0x983e766948cbccb016c018cd6c6d19d054a7a80faa3d57656e4f58406a611b825a1225b45c955d55a127977e728360701f857320b5862e77ae2fb171 ++
      wordBlock 8 60 0x6432a25066998fa3519e45679ac8288e84291e68a579a6c10cc91759c438b35b8a4b415291c5539222469b94c623c747759cb7399356963b903c3343 ++
      wordBlock 8 30 0x301040708000b090a020605c3376b81308924638b442b0d3aa026318c8d).toArray

theorem row534_length : List.length (alpha1betaModes.m605.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 605).kinds)) = 210 := by decide +kernel

theorem row534_window0 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,4,3,1,2,5],[0,3,4,2,1,5]⟩ (stencil GateBits.models[10]! 605).kinds (stencil GateBits.models[3]! 534).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m605.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 605).kinds)) beta1betaModes.m534.bad row534_addresses 0 100 = true := by decide +kernel

theorem row534_window1 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,4,3,1,2,5],[0,3,4,2,1,5]⟩ (stencil GateBits.models[10]! 605).kinds (stencil GateBits.models[3]! 534).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m605.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 605).kinds)) beta1betaModes.m534.bad row534_addresses 100 100 = true := by decide +kernel

theorem row534_window2 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,4,3,1,2,5],[0,3,4,2,1,5]⟩ (stencil GateBits.models[10]! 605).kinds (stencil GateBits.models[3]! 534).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m605.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 605).kinds)) beta1betaModes.m534.bad row534_addresses 200 10 = true := by decide +kernel

theorem row534 : Transfer.Receipt (stencil GateBits.models[10]! 605) (stencil GateBits.models[3]! 534)
    (alpha1betaModes.m605.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 605).kinds)) beta1betaModes.m534.bad := by
  refine ⟨.restore ⟨2,5,3,1⟩,⟨[3,2,0,1,4,0],[0,4,3,1,2,5],[0,3,4,2,1,5]⟩,row534_addresses,by decide +kernel,by decide +kernel,Transfer.checked_windows ?_⟩
  have h := (Transfer.window_join (Transfer.window_join row534_window0 row534_window1) row534_window2)
  rw [row534_length]
  exact h

theorem row544 : Transfer.Receipt (stencil GateBits.models[10]! 615) (stencil GateBits.models[3]! 544)
    (alpha1betaModes.m615.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 615).kinds)) beta1betaModes.m544.bad :=
  ⟨.restore ⟨2,5,3,1⟩,⟨[3,2,0,1,4,0],[0,4,1,3,2,5],[0,2,4,3,1,5]⟩,(wordBlock 7 60 0x8a94bc768113180b227540ee4355382444f7474550ac785d1ae3648c54add8e9561e0f9764fac213292d23369a84eddb1a32a4db8 ++
      wordBlock 7 30 0x200040f50bf5e8a09324061ae6090a3184ca223660a3036a55f16).toArray,
    by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem row550 : Transfer.Receipt (stencil GateBits.models[10]! 589) (stencil GateBits.models[3]! 550)
    (alpha1betaModes.m589.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 589).kinds)) beta1betaModes.m550.bad :=
  ⟨.restore ⟨2,5,3,1⟩,⟨[3,2,0,1,4,0],[0,4,2,1,3,5],[0,3,2,4,1,5]⟩,(wordBlock 6 60 0x94a766556184cd24da39b25c85f81e8e236b5d8a292ccaacbafb71c34df5d85e3ae4700293b0d19f20506483d4).toArray,
    by decide +kernel,by decide +kernel,by decide +kernel⟩

def row552_addresses : Array Nat := (wordBlock 8 60 0xf15bbccd6bbf6c458c2f9db05cd7b1c44630986dc387e65494e888891a3eed86acad1928e2aedb3fb8ddabe1681855f869f02975f26a67ecf7e0ebf6 ++
      wordBlock 8 60 0x723a7323242593ef9f52b653b73b743c3dda2726c147317c1b5da156b957ba402a95e758bb41764277dc2b594378c6d28a2c8b9baf5a79442d962e97 ++
      wordBlock 8 60 0x1ede9cbe1fdff360ca6162cc645f4a4b4cb3373620912192e5c84db4b5ce8399d86ed0c0387165174ef4c57b4feef5662281cf828485d1aa80515039 ++
      wordBlock 8 60 0x302080e0d07060b13140a09486f3370a3a4a6d3a7d5a5bdd9d48dd69e1c8e5ec29a32e3e97d7e1534eaa2c9a0cbc749b2637ae4357f1d8f90a8a916 ++
      wordBlock 8 9 0x5120f010c00041011).toArray

theorem row552_length : List.length (alpha1betaModes.m613.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 613).kinds)) = 249 := by decide +kernel

theorem row552_window0 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,4,3,1,2,5],[0,3,4,2,1,5]⟩ (stencil GateBits.models[10]! 613).kinds (stencil GateBits.models[3]! 552).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m613.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 613).kinds)) beta1betaModes.m552.bad row552_addresses 0 100 = true := by decide +kernel

theorem row552_window1 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,4,3,1,2,5],[0,3,4,2,1,5]⟩ (stencil GateBits.models[10]! 613).kinds (stencil GateBits.models[3]! 552).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m613.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 613).kinds)) beta1betaModes.m552.bad row552_addresses 100 100 = true := by decide +kernel

theorem row552_window2 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,4,3,1,2,5],[0,3,4,2,1,5]⟩ (stencil GateBits.models[10]! 613).kinds (stencil GateBits.models[3]! 552).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m613.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 613).kinds)) beta1betaModes.m552.bad row552_addresses 200 49 = true := by decide +kernel

theorem row552 : Transfer.Receipt (stencil GateBits.models[10]! 613) (stencil GateBits.models[3]! 552)
    (alpha1betaModes.m613.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 613).kinds)) beta1betaModes.m552.bad := by
  refine ⟨.restore ⟨2,5,3,1⟩,⟨[3,2,0,1,4,0],[0,4,3,1,2,5],[0,3,4,2,1,5]⟩,row552_addresses,by decide +kernel,by decide +kernel,Transfer.checked_windows ?_⟩
  have h := (Transfer.window_join (Transfer.window_join row552_window0 row552_window1) row552_window2)
  rw [row552_length]
  exact h

def row578_addresses : Array Nat := (wordBlock 7 60 0xf7ea1c4970a0f9f126573e53e86fdd7ef63c5ab5ce8d17efc8f23af499376eca7532e4d3a2b55b15ed5befdb8f0b9768d2c187367 ++
      wordBlock 7 60 0x6ad80011a314271025ebe08143862648e1b2c5ddbc040cf1d224050b1c3ca153064d3368c5923489532f60a56ae54e5d37716603f ++
      wordBlock 7 6 0x112158acfa0).toArray

theorem row578_length : List.length (alpha1betaModes.m1303.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1303).kinds)) = 126 := by decide +kernel

theorem row578_window0 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,3,2,1,5,4],[0,3,2,1,5,4]⟩ (stencil GateBits.models[10]! 1303).kinds (stencil GateBits.models[3]! 578).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1303.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1303).kinds)) beta1betaModes.m578.bad row578_addresses 0 100 = true := by decide +kernel

theorem row578_window1 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,3,2,1,5,4],[0,3,2,1,5,4]⟩ (stencil GateBits.models[10]! 1303).kinds (stencil GateBits.models[3]! 578).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1303.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1303).kinds)) beta1betaModes.m578.bad row578_addresses 100 26 = true := by decide +kernel

theorem row578 : Transfer.Receipt (stencil GateBits.models[10]! 1303) (stencil GateBits.models[3]! 578)
    (alpha1betaModes.m1303.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1303).kinds)) beta1betaModes.m578.bad := by
  refine ⟨.restore ⟨2,5,3,1⟩,⟨[3,2,0,1,4,0],[0,3,2,1,5,4],[0,3,2,1,5,4]⟩,row578_addresses,by decide +kernel,by decide +kernel,Transfer.checked_windows ?_⟩
  have h := (Transfer.window_join row578_window0 row578_window1)
  rw [row578_length]
  exact h

end Seven.GateSheet.beta1betaTransfers34
