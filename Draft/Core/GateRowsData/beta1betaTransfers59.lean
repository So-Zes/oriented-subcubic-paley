module

public import Draft.Core.GateRowsData.beta1betaModesPart1
public import Draft.Core.GateRowsData.beta1betaModesPart2
public import Draft.Core.GateRowsData.beta1betaModesPart3
public import Draft.Core.GateRowsData.beta1betaModesPart4
public import Draft.Core.GateTransferReceipt

@[expose] public section

/-! # Rule maps and permuted exception indices on the printed elementary gate -/

namespace Seven.GateSheet.beta1betaTransfers59

open GateBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def row2452_addresses : Array Nat := (wordBlock 8 60 0x857f838a797e8288738974726b716870696a6d6e6f6c605d67615e63626465665f434d55444e464247564c4554574849584f5059514a525a4b5c5b53 ++
      wordBlock 8 60 0xbbc2c3b6b9b0bcc4babdc5b1a3a79fa8a0a99798a6aa999b9c96a5ada2a4ab9aa19dac9e8f8b8e908c9192958d93947d86877778807a7b8475767c81 ++
      wordBlock 8 60 0x3c3541383b29332e27282f2b2c263031322a2d24251e2021191c161b23171d181f1a22141512130d0c0f0e10110b0a09bfb7c0b2b4b5beb3aeafc1b8 ++
      wordBlock 8 18 0x807050604020300013d393a3e3f36373440).toArray

theorem row2452_length : List.length beta1betaModes.m858.bad = 198 := by decide +kernel

theorem row2452_window0 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,4,2,3,6,5],[1,0,3,4,2,6,5]⟩ (stencil GateBits.models[3]! 858).kinds (stencil GateBits.models[3]! 2452).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m858.bad beta1betaModes.m2452.bad row2452_addresses 0 100 = true := by decide +kernel

theorem row2452_window1 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,4,2,3,6,5],[1,0,3,4,2,6,5]⟩ (stencil GateBits.models[3]! 858).kinds (stencil GateBits.models[3]! 2452).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m858.bad beta1betaModes.m2452.bad row2452_addresses 100 98 = true := by decide +kernel

theorem row2452 : Transfer.Receipt (stencil GateBits.models[3]! 858) (stencil GateBits.models[3]! 2452)
    beta1betaModes.m858.bad beta1betaModes.m2452.bad := by
  refine ⟨.reverse,⟨[3,2,1,0,5,4],[1,0,4,2,3,6,5],[1,0,3,4,2,6,5]⟩,row2452_addresses,by decide +kernel,by decide +kernel,Transfer.checked_windows ?_⟩
  have h := (Transfer.window_join row2452_window0 row2452_window1)
  rw [row2452_length]
  exact h

theorem row2454 : Transfer.Receipt (stencil GateBits.models[3]! 834) (stencil GateBits.models[3]! 2454)
    beta1betaModes.m834.bad beta1betaModes.m2454.bad :=
  ⟨.reverse,⟨[3,2,1,0,5,4],[1,0,2,3,5,4],[1,0,2,3,5,4]⟩,(wordBlock 5 30 0x37ceeb19a56569de117a5ab63946190a740801).toArray,
    by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem row2461 : Transfer.Receipt (stencil GateBits.models[3]! 841) (stencil GateBits.models[3]! 2461)
    beta1betaModes.m841.bad beta1betaModes.m2461.bad :=
  ⟨.reverse,⟨[3,2,1,0,5,4],[1,0,4,3,2,6,5],[1,0,4,3,2,6,5]⟩,(wordBlock 4 10 0x2103987456).toArray,
    by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem row2462 : Transfer.Receipt (stencil GateBits.models[3]! 868) (stencil GateBits.models[3]! 2462)
    beta1betaModes.m868.bad beta1betaModes.m2462.bad :=
  ⟨.reverse,⟨[3,2,1,0,5,4],[1,0,4,3,2,6,5],[1,0,4,3,2,6,5]⟩,(wordBlock 6 52 0xc204051549341130d38f28b2481c4146cf2c2fbadc68ae9aa7b269639227e179d81c6da6585d6).toArray,
    by decide +kernel,by decide +kernel,by decide +kernel⟩

def row2464_addresses : Array Nat := (wordBlock 8 60 0x93a28c88918e898d928f8a908b777885867d80797e7f8782837c75817a7b76846a6e74736d706f716b726c646869635f6661676265605c5d5e595a5b ++
      wordBlock 8 60 0x1a1e1f181615121017141311070f08040c0b09050d0a060eb7aeafb6ada7aba8b0b4a6b8b1a9aab2b3acb5a5969795a39c9e9fa19d99a49894a09a9b ++
      wordBlock 8 60 0x57555654525350514745434a4b4c4d4e4f494448463d3e423c3f3b40413933343538363a3732302b2a2f2c312d2e2223292526242728211d1c191b20 ++
      wordBlock 8 5 0x302010058).toArray

theorem row2464_length : List.length beta1betaModes.m844.bad = 185 := by decide +kernel

theorem row2464_window0 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,4,3,2,6,5],[1,0,4,3,2,6,5]⟩ (stencil GateBits.models[3]! 844).kinds (stencil GateBits.models[3]! 2464).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m844.bad beta1betaModes.m2464.bad row2464_addresses 0 100 = true := by decide +kernel

theorem row2464_window1 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,4,3,2,6,5],[1,0,4,3,2,6,5]⟩ (stencil GateBits.models[3]! 844).kinds (stencil GateBits.models[3]! 2464).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m844.bad beta1betaModes.m2464.bad row2464_addresses 100 85 = true := by decide +kernel

theorem row2464 : Transfer.Receipt (stencil GateBits.models[3]! 844) (stencil GateBits.models[3]! 2464)
    beta1betaModes.m844.bad beta1betaModes.m2464.bad := by
  refine ⟨.reverse,⟨[3,2,1,0,5,4],[1,0,4,3,2,6,5],[1,0,4,3,2,6,5]⟩,row2464_addresses,by decide +kernel,by decide +kernel,Transfer.checked_windows ?_⟩
  have h := (Transfer.window_join row2464_window0 row2464_window1)
  rw [row2464_length]
  exact h

theorem row2467 : Transfer.Receipt (stencil GateBits.models[3]! 847) (stencil GateBits.models[3]! 2467)
    beta1betaModes.m847.bad beta1betaModes.m2467.bad :=
  ⟨.reverse,⟨[3,2,1,0,5,4],[1,0,4,3,2,6,5],[1,0,4,3,2,6,5]⟩,([]).toArray,
    by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem row2468 : Transfer.Receipt (stencil GateBits.models[3]! 874) (stencil GateBits.models[3]! 2468)
    beta1betaModes.m874.bad beta1betaModes.m2468.bad :=
  ⟨.reverse,⟨[3,2,1,0,5,4],[1,0,4,3,2,6,5],[1,0,4,3,2,6,5]⟩,(wordBlock 7 60 0xb55ec55ad4694a913e84b99267539b523c68915e3d7ce20c276de1b97f01d325acda2e56b18aa6ac17b63e790214e994294689225 ++
      wordBlock 7 33 0x404e9c3668c982848b932a58890183478e162038a120c2060b6ee59).toArray,
    by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem row2469 : Transfer.Receipt (stencil GateBits.models[3]! 823) (stencil GateBits.models[3]! 2469)
    beta1betaModes.m823.bad beta1betaModes.m2469.bad :=
  ⟨.reverse,⟨[3,2,1,0,5,4],[1,0,3,4,2,6,5],[1,0,4,2,3,6,5]⟩,(wordBlock 2 3 0x6).toArray,
    by decide +kernel,by decide +kernel,by decide +kernel⟩

def row2470_addresses : Array Nat := (wordBlock 9 60 0x60ac54a94532794e994d26d3a9c5224d50a9552ad30a3572593ea050a892ead4aab0f88945245068846238ec8147a491a773a9e0f2903e9ecfc7f4022d088242a18f487 ++
      wordBlock 9 60 0x77bb59ae672ba1ced168391dcce67bad96d36a369b6dc6b35db0d970b89c6dd6f37dc0ec783a55ebb61af174b65bad572b85a3118ac663b2564b05eaf980bf612cd90ca ++
      wordBlock 9 60 0x94446552d89c522b1e8c466351b8e4764b1f904864523924c6650f884ae5d3083405eb027e3e5eef87d3ede90883c2a12f37f3f600ff86411e50581bc616f66935598ea ++
      wordBlock 9 60 0xe07c42120604c1c11068401e149ecdaa33cabd4e69549acce734ca6d3a9f509d4ee7d3fa05068543a25168d47a4526954b9bce2ab52ac55a2f2c8b4365f0e8949a4f29 ++
      wordBlock 9 60 0x291389e50289589245231208e4a26134963d1c0ec863e1c908883c20104743f1b0cc602f190c46e341a8884e2b128b448261608c5228150b82a1a0c0782e200e86c3216 ++
      wordBlock 9 45 0x90502c1006038140403020040073379c0e86e389c8d06c3699cd66935198ca5e2f98cc86230184ba5c2d968ae582c950aa53).toArray

theorem row2470_length : List.length beta1betaModes.m850.bad = 345 := by decide +kernel

theorem row2470_window0 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,5,3,4,2,7,6],[1,0,5,3,4,2,7,6]⟩ (stencil GateBits.models[3]! 850).kinds (stencil GateBits.models[3]! 2470).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m850.bad beta1betaModes.m2470.bad row2470_addresses 0 100 = true := by decide +kernel

theorem row2470_window1 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,5,3,4,2,7,6],[1,0,5,3,4,2,7,6]⟩ (stencil GateBits.models[3]! 850).kinds (stencil GateBits.models[3]! 2470).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m850.bad beta1betaModes.m2470.bad row2470_addresses 100 100 = true := by decide +kernel

theorem row2470_window2 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,5,3,4,2,7,6],[1,0,5,3,4,2,7,6]⟩ (stencil GateBits.models[3]! 850).kinds (stencil GateBits.models[3]! 2470).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m850.bad beta1betaModes.m2470.bad row2470_addresses 200 87 = true := by decide +kernel

theorem row2470_window3 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,5,3,4,2,7,6],[1,0,5,3,4,2,7,6]⟩ (stencil GateBits.models[3]! 850).kinds (stencil GateBits.models[3]! 2470).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m850.bad beta1betaModes.m2470.bad row2470_addresses 287 58 = true := by decide +kernel

theorem row2470 : Transfer.Receipt (stencil GateBits.models[3]! 850) (stencil GateBits.models[3]! 2470)
    beta1betaModes.m850.bad beta1betaModes.m2470.bad := by
  refine ⟨.reverse,⟨[3,2,1,0,5,4],[1,0,5,3,4,2,7,6],[1,0,5,3,4,2,7,6]⟩,row2470_addresses,by decide +kernel,by decide +kernel,Transfer.checked_windows ?_⟩
  have h := (Transfer.window_join (Transfer.window_join (Transfer.window_join row2470_window0 row2470_window1) row2470_window2) row2470_window3)
  rw [row2470_length]
  exact h

end Seven.GateSheet.beta1betaTransfers59
