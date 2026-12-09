module

public import Draft.Core.GateRowsData.alpha1betaModesPart1
public import Draft.Core.GateRowsData.alpha1betaModesPart6
public import Draft.Core.GateRowsData.beta1betaModesPart1
public import Draft.Core.GateRowsData.beta1betaModesPart2
public import Draft.Core.GateTransferReceipt

@[expose] public section

/-! # Rule maps and permuted exception indices on the printed elementary gate -/

namespace Seven.GateSheet.beta1betaTransfers25

open GateBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def row420_addresses : Array Nat := (wordBlock 9 60 0x7dbf26933b55a6cd6573ba22511a55262d15ac55e47247ebfa4f2883c22ad55b1586b95ba7d42130aa9d5275398c45e793b8d466633274baa6f388a44e5529964ae391b ++
      wordBlock 9 60 0xaed79b0d7b85be070466b3aa352afd81b2da773b6b35a8642dc6e465b326b36b5db19ed06e36ecf6887435eef864b2a4b26a1d11a4d177bc27f408843e411fa15067d3d ++
      wordBlock 9 60 0x361b53c9f3e1f4c664389c926946f3763d1d793c65d2d7b3d691476ab59d6eca6d3adb6e72b99a8d3a652de6f47fc025f30a2d19c4e1b258df2fa82c19bee080c0a4322 ++
      wordBlock 9 60 0x2da592e984c954725902014281560b0946a442a194ea862b183656351acde702e0180e83420301ab75c2cd68bb5e22514160baad580e07ac5648d4724524c7640687024 ++
      wordBlock 9 60 0x2393ca08b46269363e1f848268f482f57c4824a713a29140f478aa54980be3628a8032404a950a45357ac066345fb006a7e1b928e65700004201104024e8753d1ecb025 ++
      wordBlock 9 60 0xf07c140b56ab972ba178c0d0690e870763a4421cbc5d188c8964c3b1dd42a21309c04033fa014aa626938f07910880562a6230cc4611110c888141114dc2316194b446 ++
      wordBlock 9 9 0x18168b882423319d6ab6).toArray

theorem row420_length : List.length (alpha1betaModes.m1837.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1837).kinds)) = 369 := by decide +kernel

theorem row420_window0 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,3,2,1,5,4],[0,3,2,1,5,4]⟩ (stencil GateBits.models[10]! 1837).kinds (stencil GateBits.models[3]! 420).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1837.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1837).kinds)) beta1betaModes.m420.bad row420_addresses 0 100 = true := by decide +kernel

theorem row420_window1 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,3,2,1,5,4],[0,3,2,1,5,4]⟩ (stencil GateBits.models[10]! 1837).kinds (stencil GateBits.models[3]! 420).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1837.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1837).kinds)) beta1betaModes.m420.bad row420_addresses 100 100 = true := by decide +kernel

theorem row420_window2 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,3,2,1,5,4],[0,3,2,1,5,4]⟩ (stencil GateBits.models[10]! 1837).kinds (stencil GateBits.models[3]! 420).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1837.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1837).kinds)) beta1betaModes.m420.bad row420_addresses 200 87 = true := by decide +kernel

theorem row420_window3 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,3,2,1,5,4],[0,3,2,1,5,4]⟩ (stencil GateBits.models[10]! 1837).kinds (stencil GateBits.models[3]! 420).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1837.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1837).kinds)) beta1betaModes.m420.bad row420_addresses 287 70 = true := by decide +kernel

theorem row420_window4 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,3,2,1,5,4],[0,3,2,1,5,4]⟩ (stencil GateBits.models[10]! 1837).kinds (stencil GateBits.models[3]! 420).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1837.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1837).kinds)) beta1betaModes.m420.bad row420_addresses 357 12 = true := by decide +kernel

theorem row420 : Transfer.Receipt (stencil GateBits.models[10]! 1837) (stencil GateBits.models[3]! 420)
    (alpha1betaModes.m1837.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1837).kinds)) beta1betaModes.m420.bad := by
  refine ⟨.restore ⟨2,5,3,1⟩,⟨[3,2,0,1,4,0],[0,3,2,1,5,4],[0,3,2,1,5,4]⟩,row420_addresses,by decide +kernel,by decide +kernel,Transfer.checked_windows ?_⟩
  have h := (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join row420_window0 row420_window1) row420_window2) row420_window3) row420_window4)
  rw [row420_length]
  exact h

def row424_addresses : Array Nat := (wordBlock 8 60 0xa5a48b8aa1a0c3c2a9a8d7d678799190e3e2a7a68283b1b0d9d8848595948e8fabaac9c8b3b2dfde9a9b99989e9fcfceadacd5d4b7b67a7b9c9d8687 ++
      wordBlock 8 60 0x545538396564a3a2c5c4b5b4dadb7574dddc7f7ebdbcafaecacb7776d3d281808d8cc1c0b9b8d1d08988bfbe9392cccd7372e1e07d7cbbba9796c7c6 ++
      wordBlock 8 60 0x8096a6b0e0f606116174a4b46475b5a3d3c181922234c4d06075c5d3f3e1a1b41406c6d242552530a0b1213626326274f4e2e2f5657141548492a2b ++
      wordBlock 8 48 0x333228294243585900016e6f31302c2d35345e5f4445686904051f1e1d1c0c0d2120707136375051020310113a3b6667).toArray

theorem row424_length : List.length (alpha1betaModes.m1787.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1787).kinds)) = 228 := by decide +kernel

theorem row424_window0 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,3,2,1,5,4],[0,3,2,1,5,4]⟩ (stencil GateBits.models[10]! 1787).kinds (stencil GateBits.models[3]! 424).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1787.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1787).kinds)) beta1betaModes.m424.bad row424_addresses 0 100 = true := by decide +kernel

theorem row424_window1 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,3,2,1,5,4],[0,3,2,1,5,4]⟩ (stencil GateBits.models[10]! 1787).kinds (stencil GateBits.models[3]! 424).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1787.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1787).kinds)) beta1betaModes.m424.bad row424_addresses 100 100 = true := by decide +kernel

theorem row424_window2 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,3,2,1,5,4],[0,3,2,1,5,4]⟩ (stencil GateBits.models[10]! 1787).kinds (stencil GateBits.models[3]! 424).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1787.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1787).kinds)) beta1betaModes.m424.bad row424_addresses 200 28 = true := by decide +kernel

theorem row424 : Transfer.Receipt (stencil GateBits.models[10]! 1787) (stencil GateBits.models[3]! 424)
    (alpha1betaModes.m1787.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1787).kinds)) beta1betaModes.m424.bad := by
  refine ⟨.restore ⟨2,5,3,1⟩,⟨[3,2,0,1,4,0],[0,3,2,1,5,4],[0,3,2,1,5,4]⟩,row424_addresses,by decide +kernel,by decide +kernel,Transfer.checked_windows ?_⟩
  have h := (Transfer.window_join (Transfer.window_join row424_window0 row424_window1) row424_window2)
  rw [row424_length]
  exact h

end Seven.GateSheet.beta1betaTransfers25
