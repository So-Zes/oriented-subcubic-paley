module

public import Draft.Core.GateMirrorBank
public import Draft.Core.GatePackedModel
public import Draft.Core.GateRowsData.alpha1betaModesPart1
public import Draft.Core.GateRowsData.alpha1betaModesPart3
public import Draft.Core.GateRowsData.alpha1betaModesPart5
public import Draft.Core.GateRowsData.alpha1betaModesPart6
public import Draft.Core.GateSuppressedTable
public import Draft.Parts.Tables.GateG1_07

@[expose] public section

/-! # Coverage of the elementary signed stencils -/

namespace Seven.GateCore.CompactRows

open GateBits GateTable

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem cover1_1082 : Covers (packedStencil 1 1082).kinds (packedStencil 1 1082).rules alpha1betaModes.m1082.bad := by
  have tmp : Covers (packedStencil 1 1082).kinds (packedStencil 1 1082).rules Seven.GateG1.B147 :=
    cover_of_table (ks := (packedStencil 1 1082).kinds) (rs := (packedStencil 1 1082).rules)
      (ws := Seven.GateG1.W147) (bad := Seven.GateG1.B147) (packedStencil 1 1082).tagged
      (RefereeRows.table (P:=(packedStencil 1 1082)) (M:=Seven.GateG1.P147) (words:=Seven.GateG1.W147) (bad:=Seven.GateG1.B147)
        (by decide +kernel) (by decide +kernel) Seven.GateG1.T147)
  apply tmp.mono_bad
  intro w hw
  exact imagesHit_mem (f:=id) (addresses:=(wordBlock 9 60 0x1d8e872381b8d86a34198c86230178b85a2c158a85228138984a241188842200f8783a1c0d86832180b8582a14098482210078381a0c058281208038180a04018080200 ++
      wordBlock 9 60 0x3b9d8ea74399c8e270379b8da6c359a8d26833998ca6431988c2602f978ba5c2d968b2582b958aa5429948a250279389a4c259289248239188a442190882401f8f87a3c ++
      wordBlock 9 60 0x59ac962b057ab95aac55aa952a853a994aa451a8942a04fa793a9c4da6932984ba592a9449a49229047a391a8c45a29128843a190a8441a0902803f9f8fa7c3d9e8f278 ++
      wordBlock 9 60 0x77bb9daec75ba9d2e873b99cae471b89c2e06fb79badc6db69b2d86bb59aad469b49a2d067b399acc65b2992c863b198ac461b0982c05faf97abc5dae972b85bad96ab4 ++
      wordBlock 9 60 0x95caa532893c9a4b2491c8a43208fc7a3b1c8dc6a33188bc5a2b1489c4a231087c3a1b0c85c2a130883c1a0b0481c0a03007fbf9fafc7dbe9f2f87bbd9eaf479bc9e2f0 ++
      wordBlock 9 60 0xb3d9acb64b1d8ac360afd7abb5cadd6ab358abd5aab54a9d4aa350a7d3a9b4ca5d2a9348a3d1a8b44a1d0a83409fcfa7b3c9dcea73389bcda6b3499cca633097cba5b2c ++
      wordBlock 9 60 0xd1e8b43a0cfe7b3b9ccde6b3398cbe5b2b94c9e4b2390c7e3b1b8cc5e2b1388c3e1b0b84c1e0b0380bfdfafb7cbddeaf378bbddaeb74b9dcae370b7dbadb6cb5daad368 ++
      wordBlock 9 21 0x1b8dbedb6bb4d9ecb63b0d7ebb5bacd5eab53a8d3e9b4ba4).toArray) (by decide +kernel) w hw

end Seven.GateCore.CompactRows
