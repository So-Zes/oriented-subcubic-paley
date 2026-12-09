module

public import Draft.Core.GatePackedModel
public import Draft.Core.GateRowsData.Compact2Level0Part2
public import Draft.Core.GateRowsData.Compact2Level0Part5
public import Draft.Core.GateRowsData.Compact2Level0Part6
public import Draft.Core.GateRowsData.gamma0betaModes
public import Draft.Core.GateSuppressedTable

@[expose] public section

/-! # Coverage of the elementary signed stencils -/

namespace Seven.GateCore.CompactRows

open GateBits GateTable

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem cover2_954 : Covers (packedStencil 2 954).kinds (packedStencil 2 954).rules gamma0betaModes.m954.bad := by
  let n : GateRenaming := ⟨[1,0,3,2,4],[0,2,1,3,4],[0,2,1,3,4]⟩
  have first := cover2_410.turned (by decide +kernel) (packedStencil 2 410).tagged
  apply n.covered first (by decide +kernel) (by decide +kernel)
  intro w hw
  exact imagesHit_mem (f:=n.wordBack (packedStencil 2 410).kinds (packedStencil 2 954).kinds) (addresses:=([]).toArray) (by decide +kernel) w hw

theorem cover2_1074 : Covers (packedStencil 2 1074).kinds (packedStencil 2 1074).rules gamma0betaModes.m1074.bad := by
  let n : GateRenaming := ⟨[1,0,3,2,4],[0,2,1,3,5,4],[0,2,1,3,5,4]⟩
  have first := cover2_1068.turned (by decide +kernel) (packedStencil 2 1068).tagged
  apply n.covered first (by decide +kernel) (by decide +kernel)
  intro w hw
  exact imagesHit_mem (f:=n.wordBack (packedStencil 2 1068).kinds (packedStencil 2 1074).kinds) (addresses:=([]).toArray) (by decide +kernel) w hw

theorem cover2_1090 : Covers (packedStencil 2 1090).kinds (packedStencil 2 1090).rules gamma0betaModes.m1090.bad := by
  let n : GateRenaming := ⟨[1,0,3,2,4],[0,3,2,1,4,6,5],[0,3,2,1,4,6,5]⟩
  have first := cover2_1084.turned (by decide +kernel) (packedStencil 2 1084).tagged
  apply n.covered first (by decide +kernel) (by decide +kernel)
  intro w hw
  exact imagesHit_mem (f:=n.wordBack (packedStencil 2 1084).kinds (packedStencil 2 1090).kinds) (addresses:=(wordBlock 8 60 0xb6a78f81b88b8cc0d7d6d8d97bf7efa2a3a6959496977ce8f8f0a4a5b9e798c2e0cdceaeadafb0c1e97ee1f6ba8d8edaf1e2bfcfd0b1a18acc93acd5 ++
      wordBlock 8 60 0xc6a9aaf2f3f5f48384c7d2d3ee7fc4c9c8cacbd1d49b9c85e3e4e6e59091809e9d9fa0b7a8abb27ddf82878688899299eaebeceddbdcdddec3b3b4b5 ++
      wordBlock 8 60 0x1d265429005d75767877154727333c4a5e5f616001160f283435791e486c203d3e403f037a170a1f55564114496d6e62313252536a6b9abbbcbebdc5 ++
      wordBlock 8 60 0x2d2c636438393618191a1b70024b4c65666867717210111213214d5a5b6f0522232425582e2f4e4f5150595c0b0c0d0e1c6973740607080946303a3b ++
      wordBlock 8 9 0x45737424344452a2b).toArray) (by decide +kernel) w hw

theorem cover2_1092 : Covers (packedStencil 2 1092).kinds (packedStencil 2 1092).rules gamma0betaModes.m1092.bad := by
  let n : GateRenaming := ⟨[1,0,3,2,4],[0,3,2,1,4,6,5],[0,3,2,1,4,6,5]⟩
  have first := cover2_1066.turned (by decide +kernel) (packedStencil 2 1066).tagged
  apply n.covered first (by decide +kernel) (by decide +kernel)
  intro w hw
  exact imagesHit_mem (f:=n.wordBack (packedStencil 2 1066).kinds (packedStencil 2 1092).kinds) (addresses:=(wordBlock 8 60 0x688d695d5e5f606166706267636477806578797a866a6b7b4e6c6d6e6f7187884f7c7d7e7f50898a8b8c747590918384859276727381828e8f535152 ++
      wordBlock 8 60 0x21050644192324482526220c4a4b0a0b4d0f27282a29102b2c2d0d0e331a2f303132372e1434351213361745461516471104095455565758595a5b5c ++
      wordBlock 8 27 0x23839033a3b3d3c3e0001491840414c42433f071b1c1e1d081f20).toArray) (by decide +kernel) w hw

theorem cover2_1098 : Covers (packedStencil 2 1098).kinds (packedStencil 2 1098).rules gamma0betaModes.m1098.bad := by
  let n : GateRenaming := ⟨[1,0,3,2,4],[0,2,1,3,5,4],[0,2,1,3,5,4]⟩
  have first := cover2_1060.turned (by decide +kernel) (packedStencil 2 1060).tagged
  apply n.covered first (by decide +kernel) (by decide +kernel)
  intro w hw
  exact imagesHit_mem (f:=n.wordBack (packedStencil 2 1060).kinds (packedStencil 2 1098).kinds) (addresses:=([]).toArray) (by decide +kernel) w hw

theorem cover2_1108 : Covers (packedStencil 2 1108).kinds (packedStencil 2 1108).rules gamma0betaModes.m1108.bad := by
  let n : GateRenaming := ⟨[1,0,3,2,4],[0,2,1,3,5,4],[0,2,1,3,5,4]⟩
  have first := cover2_1082.turned (by decide +kernel) (packedStencil 2 1082).tagged
  apply n.covered first (by decide +kernel) (by decide +kernel)
  intro w hw
  exact imagesHit_mem (f:=n.wordBack (packedStencil 2 1082).kinds (packedStencil 2 1108).kinds) (addresses:=(wordBlock 7 60 0x60d0b3f83230c08b31ebeb18f164cba77c6871e53b794aad4ad5eeee9b6614996e5d4f9d428dcc1a2253bd7f56be1c6d5bcd9f66d ++
      wordBlock 7 54 0x1027500c48a1e010a246915b32a109a954206983268db20e3089204998b56cddc171c50e1d3c7d6050c2c8014ab572f).toArray) (by decide +kernel) w hw

theorem cover2_1116 : Covers (packedStencil 2 1116).kinds (packedStencil 2 1116).rules gamma0betaModes.m1116.bad := by
  let n : GateRenaming := ⟨[1,0,3,2,4],[0,2,1,3,5,4],[0,2,1,3,5,4]⟩
  have first := cover2_1058.turned (by decide +kernel) (packedStencil 2 1058).tagged
  apply n.covered first (by decide +kernel) (by decide +kernel)
  intro w hw
  exact imagesHit_mem (f:=n.wordBack (packedStencil 2 1058).kinds (packedStencil 2 1116).kinds) (addresses:=(wordBlock 5 30 0x2e10c0531da44a98b43e1c8ca74dd6d7ee33a).toArray) (by decide +kernel) w hw

theorem cover2_1152 : Covers (packedStencil 2 1152).kinds (packedStencil 2 1152).rules gamma0betaModes.m1152.bad := by
  let n : GateRenaming := ⟨[1,0,3,2,4],[0,1,2,4,3],[0,1,2,4,3]⟩
  have first := cover2_1140.turned (by decide +kernel) (packedStencil 2 1140).tagged
  apply n.covered first (by decide +kernel) (by decide +kernel)
  intro w hw
  exact imagesHit_mem (f:=n.wordBack (packedStencil 2 1140).kinds (packedStencil 2 1152).kinds) (addresses:=(wordBlock 6 42 0xb3130421100c914628d3911d420f49855c59969d8288976e18e499e7e59e9).toArray) (by decide +kernel) w hw

theorem cover2_1164 : Covers (packedStencil 2 1164).kinds (packedStencil 2 1164).rules gamma0betaModes.m1164.bad := by
  let n : GateRenaming := ⟨[1,0,3,2,4],[0,2,1,3,5,4],[0,2,1,3,5,4]⟩
  have first := cover2_1144.turned (by decide +kernel) (packedStencil 2 1144).tagged
  apply n.covered first (by decide +kernel) (by decide +kernel)
  intro w hw
  exact imagesHit_mem (f:=n.wordBack (packedStencil 2 1144).kinds (packedStencil 2 1164).kinds) (addresses:=(wordBlock 7 60 0x405463c7b266d2c3a2bd87d020c49d774d9b50a2ca974ef62b773365dbb386f8f55ce3c9c685675ab5ee87228bbbf833bf991a7d4 ++
      wordBlock 7 54 0x17ae448440d1c44d2446999a7500c48f2c5d2b160d8212306ce2a52ad90a2674035687829432056ac3e1838b2009c37).toArray) (by decide +kernel) w hw

theorem cover2_1170 : Covers (packedStencil 2 1170).kinds (packedStencil 2 1170).rules gamma0betaModes.m1170.bad := by
  let n : GateRenaming := ⟨[1,0,3,2,4],[0,2,1,3,5,4],[0,2,1,3,5,4]⟩
  have first := cover2_1138.turned (by decide +kernel) (packedStencil 2 1138).tagged
  apply n.covered first (by decide +kernel) (by decide +kernel)
  intro w hw
  exact imagesHit_mem (f:=n.wordBack (packedStencil 2 1138).kinds (packedStencil 2 1170).kinds) (addresses:=(wordBlock 5 18 0x871180808cab8262d7a9cc).toArray) (by decide +kernel) w hw

theorem cover2_1188 : Covers (packedStencil 2 1188).kinds (packedStencil 2 1188).rules gamma0betaModes.m1188.bad := by
  let n : GateRenaming := ⟨[1,0,3,2,4],[0,1,2,4,3],[0,1,2,4,3]⟩
  have first := cover2_1136.turned (by decide +kernel) (packedStencil 2 1136).tagged
  apply n.covered first (by decide +kernel) (by decide +kernel)
  intro w hw
  exact imagesHit_mem (f:=n.wordBack (packedStencil 2 1136).kinds (packedStencil 2 1188).kinds) (addresses:=(wordBlock 6 54 0x4024a20d0841565d81996873ce4934432cc41455eb34d5f932ce0bafb65aabc279a8c62863a5d71b).toArray) (by decide +kernel) w hw

theorem cover2_1544 : Covers (packedStencil 2 1544).kinds (packedStencil 2 1544).rules gamma0betaModes.m1544.bad := by
  let n : GateRenaming := ⟨[1,0,3,2,4],[0,2,1,3,4],[0,2,1,3,4]⟩
  have first := cover2_630.turned (by decide +kernel) (packedStencil 2 630).tagged
  apply n.covered first (by decide +kernel) (by decide +kernel)
  intro w hw
  exact imagesHit_mem (f:=n.wordBack (packedStencil 2 630).kinds (packedStencil 2 1544).kinds) (addresses:=([]).toArray) (by decide +kernel) w hw

end Seven.GateCore.CompactRows
