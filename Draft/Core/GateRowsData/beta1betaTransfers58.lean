module

public import Draft.Core.GateRowsData.beta1betaModesPart0
public import Draft.Core.GateRowsData.beta1betaModesPart1
public import Draft.Core.GateRowsData.beta1betaModesPart2
public import Draft.Core.GateRowsData.beta1betaModesPart3
public import Draft.Core.GateRowsData.beta1betaModesPart4
public import Draft.Core.GateTransferReceipt

@[expose] public section

/-! # Rule maps and permuted exception indices on the printed elementary gate -/

namespace Seven.GateSheet.beta1betaTransfers58

open GateBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem row2307 : Transfer.Receipt (stencil GateBits.models[3]! 2281) (stencil GateBits.models[3]! 2307)
    beta1betaModes.m2281.bad beta1betaModes.m2307.bad :=
  ⟨.reverse,⟨[3,2,1,0,5,4],[1,0,3,4,2,6,5],[1,0,4,2,3,6,5]⟩,(wordBlock 2 3 0x24).toArray,
    by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem row2310 : Transfer.Receipt (stencil GateBits.models[3]! 2284) (stencil GateBits.models[3]! 2310)
    beta1betaModes.m2284.bad beta1betaModes.m2310.bad :=
  ⟨.reverse,⟨[3,2,1,0,5,4],[1,0,3,4,2,6,5],[1,0,4,2,3,6,5]⟩,(wordBlock 6 42 0x810239a496189e81d7dc6d765869359455244d38f40a3092c7143206129a27).toArray,
    by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem row2316 : Transfer.Receipt (stencil GateBits.models[3]! 2290) (stencil GateBits.models[3]! 2316)
    beta1betaModes.m2290.bad beta1betaModes.m2316.bad :=
  ⟨.reverse,⟨[3,2,1,0,5,4],[1,0,3,4,2,6,5],[1,0,4,2,3,6,5]⟩,(wordBlock 6 60 0x4524d420d3091cb281080103146f7bf3ee77eb8c31cb3d2ebf6d6dae9aac9608678a3926a1f65a75b6165dc55e ++
      wordBlock 6 3 0xf390).toArray,
    by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem row2328 : Transfer.Receipt (stencil GateBits.models[3]! 2276) (stencil GateBits.models[3]! 2328)
    beta1betaModes.m2276.bad beta1betaModes.m2328.bad :=
  ⟨.reverse,⟨[3,2,1,0,5,4],[1,0,3,2,5,4],[1,0,3,2,5,4]⟩,([]).toArray,
    by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem row2340 : Transfer.Receipt (stencil GateBits.models[3]! 2288) (stencil GateBits.models[3]! 2340)
    beta1betaModes.m2288.bad beta1betaModes.m2340.bad :=
  ⟨.reverse,⟨[3,2,1,0,5,4],[1,0,3,2,5,4],[1,0,3,2,5,4]⟩,(wordBlock 5 18 0x1f1831ae5a9274186428820).toArray,
    by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem row2438 : Transfer.Receipt (stencil GateBits.models[3]! 870) (stencil GateBits.models[3]! 2438)
    beta1betaModes.m870.bad beta1betaModes.m2438.bad :=
  ⟨.reverse,⟨[3,2,1,0,5,4],[1,0,3,2,5,4],[1,0,3,2,5,4]⟩,(wordBlock 2 3 0x24).toArray,
    by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem row2443 : Transfer.Receipt (stencil GateBits.models[3]! 849) (stencil GateBits.models[3]! 2443)
    beta1betaModes.m849.bad beta1betaModes.m2443.bad :=
  ⟨.reverse,⟨[3,2,1,0,5,4],[1,0,4,2,3,6,5],[1,0,3,4,2,6,5]⟩,([]).toArray,
    by decide +kernel,by decide +kernel,by decide +kernel⟩

def row2444_addresses : Array Nat := (wordBlock 8 60 0x968d90919495938b8f8e8c8186877c7d7e8984858a8883827f80737478727a707179777b6e76756f6a6b6668696263646567606d6c615e5f5d5c5b5a ++
      wordBlock 8 60 0x33323135342f302e2c2d292a2b24252827262122231e201f1c1b1da8afabaeb0b1b6b3b5b2b4acada9aaa79aa29d999e9fa4a5a1a0a3a69b9c979892 ++
      wordBlock 8 60 0x191a14151312110e100f0a090d0c0b060708030405010002575859565455535250514f4e4d4c4a4b48494243474644453e3f3d3c40413a3b38393637 ++
      wordBlock 8 3 0x171816).toArray

theorem row2444_length : List.length beta1betaModes.m876.bad = 183 := by decide +kernel

theorem row2444_window0 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,4,2,3,6,5],[1,0,3,4,2,6,5]⟩ (stencil GateBits.models[3]! 876).kinds (stencil GateBits.models[3]! 2444).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m876.bad beta1betaModes.m2444.bad row2444_addresses 0 100 = true := by decide +kernel

theorem row2444_window1 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,4,2,3,6,5],[1,0,3,4,2,6,5]⟩ (stencil GateBits.models[3]! 876).kinds (stencil GateBits.models[3]! 2444).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m876.bad beta1betaModes.m2444.bad row2444_addresses 100 83 = true := by decide +kernel

theorem row2444 : Transfer.Receipt (stencil GateBits.models[3]! 876) (stencil GateBits.models[3]! 2444)
    beta1betaModes.m876.bad beta1betaModes.m2444.bad := by
  refine ⟨.reverse,⟨[3,2,1,0,5,4],[1,0,4,2,3,6,5],[1,0,3,4,2,6,5]⟩,row2444_addresses,by decide +kernel,by decide +kernel,Transfer.checked_windows ?_⟩
  have h := (Transfer.window_join row2444_window0 row2444_window1)
  rw [row2444_length]
  exact h

theorem row2450 : Transfer.Receipt (stencil GateBits.models[3]! 882) (stencil GateBits.models[3]! 2450)
    beta1betaModes.m882.bad beta1betaModes.m2450.bad :=
  ⟨.reverse,⟨[3,2,1,0,5,4],[1,0,3,2,5,4],[1,0,3,2,5,4]⟩,(wordBlock 7 60 0xc10182020234287123c58105f3f6cdddbd74f1c3968d583166c94294e995ad5eb952c448d2a44078fa136749153858b992860d13 ++
      wordBlock 7 12 0x204470f1a2c60a1220385).toArray,
    by decide +kernel,by decide +kernel,by decide +kernel⟩

end Seven.GateSheet.beta1betaTransfers58
