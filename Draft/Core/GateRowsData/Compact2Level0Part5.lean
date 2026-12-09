module

public import Draft.Core.GateOrbitSupply
public import Draft.Core.GatePackedModel
public import Draft.Core.GateRowsData.GammaIrreducible6Book
public import Draft.Core.GateRowsData.GammaIrreducible6Expansion
public import Draft.Core.GateRowsData.GammaIrreducible7Book
public import Draft.Core.GateRowsData.GammaIrreducible7Expansion
public import Draft.Core.GateRowsData.GammaPrefixChecks
public import Draft.Core.GateRowsData.gamma0betaModes
public import Draft.Core.GateSuppressedTable

@[expose] public section

/-! # Coverage of the elementary signed stencils -/

namespace Seven.GateCore.CompactRows

open GateBits GateTable

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem cover2_630 : Covers (packedStencil 2 630).kinds (packedStencil 2 630).rules gamma0betaModes.m630.bad := by
  have tmp : Covers (packedStencil 2 630).kinds (packedStencil 2 630).rules GammaIrreducible6Expanded.m630.bad := by
    rw [←GammaIrreducible6Expansion.expand630]
    change Covers (packedStencil 2 630).kinds (packedStencil 2 630).rules (signedOrbit (packedStencil 2 630).kinds GammaIrreducible6Modes.m630.bad)
    apply ModeRow.orbit_covers (m:=models[2]!) (row:=GammaIrreducible6Modes.m630) (pre:=[]) (ids:=GammaPrefixes.p0)
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact GammaPrefixes.p0_complete
    · exact GammaIrreducible6Book.complete630
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=([]).toArray) (by decide +kernel) w hw

theorem cover2_652 : Covers (packedStencil 2 652).kinds (packedStencil 2 652).rules gamma0betaModes.m652.bad := by
  have tmp : Covers (packedStencil 2 652).kinds (packedStencil 2 652).rules GammaIrreducible6Expanded.m652.bad := by
    rw [←GammaIrreducible6Expansion.expand652]
    change Covers (packedStencil 2 652).kinds (packedStencil 2 652).rules (signedOrbit (packedStencil 2 652).kinds GammaIrreducible6Modes.m652.bad)
    apply ModeRow.orbit_covers (m:=models[2]!) (row:=GammaIrreducible6Modes.m652) (pre:=[]) (ids:=GammaPrefixes.p0)
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact GammaPrefixes.p0_complete
    · exact GammaIrreducible6Book.complete652
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=([]).toArray) (by decide +kernel) w hw

theorem cover2_658 : Covers (packedStencil 2 658).kinds (packedStencil 2 658).rules gamma0betaModes.m658.bad := by
  have tmp : Covers (packedStencil 2 658).kinds (packedStencil 2 658).rules GammaIrreducible6Expanded.m658.bad := by
    rw [←GammaIrreducible6Expansion.expand658]
    change Covers (packedStencil 2 658).kinds (packedStencil 2 658).rules (signedOrbit (packedStencil 2 658).kinds GammaIrreducible6Modes.m658.bad)
    apply ModeRow.orbit_covers (m:=models[2]!) (row:=GammaIrreducible6Modes.m658) (pre:=[]) (ids:=GammaPrefixes.p0)
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact GammaPrefixes.p0_complete
    · exact GammaIrreducible6Book.complete658
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=(wordBlock 2 9 0x12264).toArray) (by decide +kernel) w hw

theorem cover2_660 : Covers (packedStencil 2 660).kinds (packedStencil 2 660).rules gamma0betaModes.m660.bad := by
  have tmp : Covers (packedStencil 2 660).kinds (packedStencil 2 660).rules GammaIrreducible6Expanded.m660.bad := by
    rw [←GammaIrreducible6Expansion.expand660]
    change Covers (packedStencil 2 660).kinds (packedStencil 2 660).rules (signedOrbit (packedStencil 2 660).kinds GammaIrreducible6Modes.m660.bad)
    apply ModeRow.orbit_covers (m:=models[2]!) (row:=GammaIrreducible6Modes.m660) (pre:=[]) (ids:=GammaPrefixes.p0)
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact GammaPrefixes.p0_complete
    · exact GammaIrreducible6Book.complete660
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=([]).toArray) (by decide +kernel) w hw

theorem cover2_676 : Covers (packedStencil 2 676).kinds (packedStencil 2 676).rules gamma0betaModes.m676.bad := by
  have tmp : Covers (packedStencil 2 676).kinds (packedStencil 2 676).rules GammaIrreducible6Expanded.m676.bad := by
    rw [←GammaIrreducible6Expansion.expand676]
    change Covers (packedStencil 2 676).kinds (packedStencil 2 676).rules (signedOrbit (packedStencil 2 676).kinds GammaIrreducible6Modes.m676.bad)
    apply ModeRow.orbit_covers (m:=models[2]!) (row:=GammaIrreducible6Modes.m676) (pre:=[]) (ids:=GammaPrefixes.p0)
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact GammaPrefixes.p0_complete
    · exact GammaIrreducible6Book.complete676
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=([]).toArray) (by decide +kernel) w hw

theorem cover2_678 : Covers (packedStencil 2 678).kinds (packedStencil 2 678).rules gamma0betaModes.m678.bad := by
  have tmp : Covers (packedStencil 2 678).kinds (packedStencil 2 678).rules GammaIrreducible6Expanded.m678.bad := by
    rw [←GammaIrreducible6Expansion.expand678]
    change Covers (packedStencil 2 678).kinds (packedStencil 2 678).rules (signedOrbit (packedStencil 2 678).kinds GammaIrreducible6Modes.m678.bad)
    apply ModeRow.orbit_covers (m:=models[2]!) (row:=GammaIrreducible6Modes.m678) (pre:=[]) (ids:=GammaPrefixes.p0)
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact GammaPrefixes.p0_complete
    · exact GammaIrreducible6Book.complete678
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=([]).toArray) (by decide +kernel) w hw

theorem cover2_684 : Covers (packedStencil 2 684).kinds (packedStencil 2 684).rules gamma0betaModes.m684.bad := by
  have tmp : Covers (packedStencil 2 684).kinds (packedStencil 2 684).rules GammaIrreducible6Expanded.m684.bad := by
    rw [←GammaIrreducible6Expansion.expand684]
    change Covers (packedStencil 2 684).kinds (packedStencil 2 684).rules (signedOrbit (packedStencil 2 684).kinds GammaIrreducible6Modes.m684.bad)
    apply ModeRow.orbit_covers (m:=models[2]!) (row:=GammaIrreducible6Modes.m684) (pre:=[]) (ids:=GammaPrefixes.p0)
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact GammaPrefixes.p0_complete
    · exact GammaIrreducible6Book.complete684
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=([]).toArray) (by decide +kernel) w hw

theorem cover2_1058 : Covers (packedStencil 2 1058).kinds (packedStencil 2 1058).rules gamma0betaModes.m1058.bad := by
  have tmp : Covers (packedStencil 2 1058).kinds (packedStencil 2 1058).rules GammaIrreducible6Expanded.m1058.bad := by
    rw [←GammaIrreducible6Expansion.expand1058]
    change Covers (packedStencil 2 1058).kinds (packedStencil 2 1058).rules (signedOrbit (packedStencil 2 1058).kinds GammaIrreducible6Modes.m1058.bad)
    apply ModeRow.orbit_covers (m:=models[2]!) (row:=GammaIrreducible6Modes.m1058) (pre:=[.tip,.run]) (ids:=GammaPrefixes.p32)
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact GammaPrefixes.p32_complete
    · exact GammaIrreducible6Book.complete1058
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=(wordBlock 5 30 0x2f6ae28d62dcad779bca0e549a728c1e418820).toArray) (by decide +kernel) w hw

theorem cover2_1060 : Covers (packedStencil 2 1060).kinds (packedStencil 2 1060).rules gamma0betaModes.m1060.bad := by
  have tmp : Covers (packedStencil 2 1060).kinds (packedStencil 2 1060).rules GammaIrreducible6Expanded.m1060.bad := by
    rw [←GammaIrreducible6Expansion.expand1060]
    change Covers (packedStencil 2 1060).kinds (packedStencil 2 1060).rules (signedOrbit (packedStencil 2 1060).kinds GammaIrreducible6Modes.m1060.bad)
    apply ModeRow.orbit_covers (m:=models[2]!) (row:=GammaIrreducible6Modes.m1060) (pre:=[.tip,.mark]) (ids:=GammaPrefixes.p31)
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact GammaPrefixes.p31_complete
    · exact GammaIrreducible6Book.complete1060
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=([]).toArray) (by decide +kernel) w hw

theorem cover2_1066 : Covers (packedStencil 2 1066).kinds (packedStencil 2 1066).rules gamma0betaModes.m1066.bad := by
  have tmp : Covers (packedStencil 2 1066).kinds (packedStencil 2 1066).rules GammaIrreducible6Expanded.m1066.bad := by
    rw [←GammaIrreducible6Expansion.expand1066]
    change Covers (packedStencil 2 1066).kinds (packedStencil 2 1066).rules (signedOrbit (packedStencil 2 1066).kinds GammaIrreducible6Modes.m1066.bad)
    apply ModeRow.orbit_covers (m:=models[2]!) (row:=GammaIrreducible6Modes.m1066) (pre:=[.tip,.mark]) (ids:=GammaPrefixes.p31)
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact GammaPrefixes.p31_complete
    · exact GammaIrreducible6Book.complete1066
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=(wordBlock 8 60 0x575655544d4c4b4a4948453837362f2e2d2c2b2a292827262524232221201f1e1d1c1b1a191817161514131211100f0e0d0c0b0a0908070605040300 ++
      wordBlock 8 60 0x34333231302625241d1c1e16141513122729282322211f201b191a17180f0e0c0b0911100d0a04030807060502666564636261605f5e5d5c5b5a5958 ++
      wordBlock 8 60 0x182426251614151213232122201f0c0b11100a0f0e090d060504030807018f8e8d8c8b9291908a89888786828185848380535251504f4e4744434235 ++
      wordBlock 8 45 0x7f7e7d7c7b7a787779767574736f6e7271706d6c6b6a69686746403f413d3c3b3a3e391d1c1e2928271b1a1917).toArray) (by decide +kernel) w hw

theorem cover2_1068 : Covers (packedStencil 2 1068).kinds (packedStencil 2 1068).rules gamma0betaModes.m1068.bad := by
  have tmp : Covers (packedStencil 2 1068).kinds (packedStencil 2 1068).rules GammaIrreducible7Expanded.m1068.bad := by
    rw [←GammaIrreducible7Expansion.expand1068]
    change Covers (packedStencil 2 1068).kinds (packedStencil 2 1068).rules (signedOrbit (packedStencil 2 1068).kinds GammaIrreducible7Modes.m1068.bad)
    apply ModeRow.orbit_covers (m:=models[2]!) (row:=GammaIrreducible7Modes.m1068) (pre:=[.tip,.run]) (ids:=GammaPrefixes.p32)
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact GammaPrefixes.p32_complete
    · exact GammaIrreducible7Book.complete1068
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=([]).toArray) (by decide +kernel) w hw

theorem cover2_1082 : Covers (packedStencil 2 1082).kinds (packedStencil 2 1082).rules gamma0betaModes.m1082.bad := by
  have tmp : Covers (packedStencil 2 1082).kinds (packedStencil 2 1082).rules GammaIrreducible7Expanded.m1082.bad := by
    rw [←GammaIrreducible7Expansion.expand1082]
    change Covers (packedStencil 2 1082).kinds (packedStencil 2 1082).rules (signedOrbit (packedStencil 2 1082).kinds GammaIrreducible7Modes.m1082.bad)
    apply ModeRow.orbit_covers (m:=models[2]!) (row:=GammaIrreducible7Modes.m1082) (pre:=[.tip,.run]) (ids:=GammaPrefixes.p32)
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact GammaPrefixes.p32_complete
    · exact GammaIrreducible7Book.complete1082
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=(wordBlock 7 60 0x468501f3c7111d36684880200284060a5ca93223c68b121c28301fbe7af1dba72a0c982e58a9426488901e3868c0e182840608080 ++
      wordBlock 7 60 0xb156a57ad4e8cfa13a6d298dda3266c582e5ab15aa5ea5b3516281820200284c58705fe1bf8edd9af76ac9a7466cf971b84c9d2a4 ++
      wordBlock 7 6 0x2f5db96ed59).toArray) (by decide +kernel) w hw

end Seven.GateCore.CompactRows
