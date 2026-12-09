module

public import Draft.Core.GateOrbitSupply
public import Draft.Core.GatePackedModel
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

theorem cover2_1084 : Covers (packedStencil 2 1084).kinds (packedStencil 2 1084).rules gamma0betaModes.m1084.bad := by
  have tmp : Covers (packedStencil 2 1084).kinds (packedStencil 2 1084).rules GammaIrreducible7Expanded.m1084.bad := by
    rw [←GammaIrreducible7Expansion.expand1084]
    change Covers (packedStencil 2 1084).kinds (packedStencil 2 1084).rules (signedOrbit (packedStencil 2 1084).kinds GammaIrreducible7Modes.m1084.bad)
    apply ModeRow.orbit_covers (m:=models[2]!) (row:=GammaIrreducible7Modes.m1084) (pre:=[.tip,.mark]) (ids:=GammaPrefixes.p31)
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact GammaPrefixes.p31_complete
    · exact GammaIrreducible7Book.complete1084
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=(wordBlock 8 60 0x81807f7e6261605f5e5d5c5b5a504f4e4d4c4b4a494847464544434241403f3e3d3c3b3a391c1b1a19181716151413120b0a09080706050403020100 ++
      wordBlock 8 60 0x333230312e342f110f100e0d0c030504010002d2d1d0cfcecdcccbcac9c8c7c6c5c4bbbab9b8b7b6b5b49897969594939291908f8e88878685848382 ++
      wordBlock 8 60 0xbcb2b3b1b0acadabaaafaea98d8c8b8a897f7e8382818078777d7b7c7a797675595453585755565251424341403e3d3b3c39464744453f3a38373635 ++
      wordBlock 8 60 0x3d3e3b3c464745443a43424041393f2a2d2c2b292826272423251f221e21201d040305000201f7f8f4f5f3f2f6edecf1f0efeeebeac2c3c0c1bfbebd ++
      wordBlock 8 60 0xe7e5e6e4e2e1dfe0dedddcdbd9dad8d7d6d5d4d3a8a7a6a4a3a2a1a09fa59e9d9c9b9a9981807f7e8382706f6e737472716d6c6a6b69686766656364 ++
      wordBlock 8 3 0xe9e3e8).toArray) (by decide +kernel) w hw

theorem cover2_1136 : Covers (packedStencil 2 1136).kinds (packedStencil 2 1136).rules gamma0betaModes.m1136.bad := by
  have tmp : Covers (packedStencil 2 1136).kinds (packedStencil 2 1136).rules GammaIrreducible7Expanded.m1136.bad := by
    rw [←GammaIrreducible7Expansion.expand1136]
    change Covers (packedStencil 2 1136).kinds (packedStencil 2 1136).rules (signedOrbit (packedStencil 2 1136).kinds GammaIrreducible7Modes.m1136.bad)
    apply ModeRow.orbit_covers (m:=models[2]!) (row:=GammaIrreducible7Modes.m1136) (pre:=[]) (ids:=GammaPrefixes.p0)
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact GammaPrefixes.p0_complete
    · exact GammaIrreducible7Book.complete1136
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=(wordBlock 6 60 0x2481c1002d74cf2c70beeb6caeaa689e69648e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040 ++
      wordBlock 6 60 0x5461440d13d0480081b6eb2baaf9a49628e175b730d74cb3c69a2781e7d55944ce2cc3431841595d86913d048a ++
      wordBlock 6 42 0x9648a3866c34d73cb181f7afb6eaeca9d6dca67a0b38c3596985c72882564d4).toArray) (by decide +kernel) w hw

theorem cover2_1138 : Covers (packedStencil 2 1138).kinds (packedStencil 2 1138).rules gamma0betaModes.m1138.bad := by
  have tmp : Covers (packedStencil 2 1138).kinds (packedStencil 2 1138).rules GammaIrreducible7Expanded.m1138.bad := by
    rw [←GammaIrreducible7Expansion.expand1138]
    change Covers (packedStencil 2 1138).kinds (packedStencil 2 1138).rules (signedOrbit (packedStencil 2 1138).kinds GammaIrreducible7Modes.m1138.bad)
    apply ModeRow.orbit_covers (m:=models[2]!) (row:=GammaIrreducible7Modes.m1138) (pre:=[.tip,.mark]) (ids:=GammaPrefixes.p31)
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact GammaPrefixes.p31_complete
    · exact GammaIrreducible7Book.complete1138
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=(wordBlock 5 24 0x7b9495a0e28c12b518a16b16a49060).toArray) (by decide +kernel) w hw

theorem cover2_1140 : Covers (packedStencil 2 1140).kinds (packedStencil 2 1140).rules gamma0betaModes.m1140.bad := by
  have tmp : Covers (packedStencil 2 1140).kinds (packedStencil 2 1140).rules GammaIrreducible7Expanded.m1140.bad := by
    rw [←GammaIrreducible7Expansion.expand1140]
    change Covers (packedStencil 2 1140).kinds (packedStencil 2 1140).rules (signedOrbit (packedStencil 2 1140).kinds GammaIrreducible7Modes.m1140.bad)
    apply ModeRow.orbit_covers (m:=models[2]!) (row:=GammaIrreducible7Modes.m1140) (pre:=[]) (ids:=GammaPrefixes.p0)
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact GammaPrefixes.p0_complete
    · exact GammaIrreducible7Book.complete1140
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=(wordBlock 6 60 0x2840c200151338c40f347189205a689e69648e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040 ++
      wordBlock 6 60 0xa666da9648a36588605955cb2944c71891484910811030103ce30d8e59227de71d658a279a98606da55759244b ++
      wordBlock 6 6 0x71f79da27).toArray) (by decide +kernel) w hw

theorem cover2_1144 : Covers (packedStencil 2 1144).kinds (packedStencil 2 1144).rules gamma0betaModes.m1144.bad := by
  have tmp : Covers (packedStencil 2 1144).kinds (packedStencil 2 1144).rules GammaIrreducible7Expanded.m1144.bad := by
    rw [←GammaIrreducible7Expansion.expand1144]
    change Covers (packedStencil 2 1144).kinds (packedStencil 2 1144).rules (signedOrbit (packedStencil 2 1144).kinds GammaIrreducible7Modes.m1144.bad)
    apply ModeRow.orbit_covers (m:=models[2]!) (row:=GammaIrreducible7Modes.m1144) (pre:=[.tip,.mark]) (ids:=GammaPrefixes.p31)
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact GammaPrefixes.p31_complete
    · exact GammaIrreducible7Book.complete1144
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=(wordBlock 7 60 0x3260e9c3668b172a509920800101c98ecd8af5aad4a74a8c180fdf3d78edca64a911a24280f9e3a70d9a3260509101c3050608080 ++
      wordBlock 7 60 0x931e345890e12f56b96ac52a94273668c983a708901e3868c1604002e1c70e2c17ef5cb76aed09f3a6cc9729d3668e1bb566c98b0 ++
      wordBlock 7 12 0xddbf56dd3b35e8cf97348).toArray) (by decide +kernel) w hw

theorem cover2_1146 : Covers (packedStencil 2 1146).kinds (packedStencil 2 1146).rules gamma0betaModes.m1146.bad := by
  have tmp : Covers (packedStencil 2 1146).kinds (packedStencil 2 1146).rules GammaIrreducible7Expanded.m1146.bad := by
    rw [←GammaIrreducible7Expansion.expand1146]
    change Covers (packedStencil 2 1146).kinds (packedStencil 2 1146).rules (signedOrbit (packedStencil 2 1146).kinds GammaIrreducible7Modes.m1146.bad)
    apply ModeRow.orbit_covers (m:=models[2]!) (row:=GammaIrreducible7Modes.m1146) (pre:=[.tip,.mark]) (ids:=GammaPrefixes.p31)
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact GammaPrefixes.p31_complete
    · exact GammaIrreducible7Book.complete1146
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=([]).toArray) (by decide +kernel) w hw

theorem cover2_1162 : Covers (packedStencil 2 1162).kinds (packedStencil 2 1162).rules gamma0betaModes.m1162.bad := by
  have tmp : Covers (packedStencil 2 1162).kinds (packedStencil 2 1162).rules GammaIrreducible7Expanded.m1162.bad := by
    rw [←GammaIrreducible7Expansion.expand1162]
    change Covers (packedStencil 2 1162).kinds (packedStencil 2 1162).rules (signedOrbit (packedStencil 2 1162).kinds GammaIrreducible7Modes.m1162.bad)
    apply ModeRow.orbit_covers (m:=models[2]!) (row:=GammaIrreducible7Modes.m1162) (pre:=[.tip,.mark]) (ids:=GammaPrefixes.p31)
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact GammaPrefixes.p31_complete
    · exact GammaIrreducible7Book.complete1162
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=(wordBlock 7 60 0x992a4bc7cf5dba66c97ae5ab152950ad3a61c3c58a060a9c88f1a2c4870a0c07ef9ebc6ad18b03260b962a50992224068c0a10080 ++
      wordBlock 7 42 0x2f5db96ed58b35eb55a8f5e3e72e1b374a911a2407cf1d4270d1b1220386bf4a8d09f3a6cb).toArray) (by decide +kernel) w hw

end Seven.GateCore.CompactRows
