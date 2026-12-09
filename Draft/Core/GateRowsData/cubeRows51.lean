module

public import Draft.Core.GateRowsData.Suffix021111
public import Draft.Core.GateRowsData.Suffix02112
public import Draft.Core.GateRowsData.cubeModes
public import Draft.Core.GateBlockSpan

@[expose] public section

/-! # Checked boundary blocks for the cube elementary gate -/

namespace Seven.GateBits.cubeRows51

def input0 : Chunk := ⟨0,
      wordBlock 24 43 0xaf5549b35549c226b1c5515cccc712cd5171d0e792d1e3a4d4e19cd4e7920558990558d90a333210e56c29eb222d5b1b2d5b2335e42d4f581b51ed6c53578c5a364e5a36767468957621ad86bd51875ad994ec9594ecad9ab236b8344ecc5223cc5323ccc15b06354908e8d21153a42ac79251ed64706a64875ac9a86d12c45689⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified0 : cubeModes.m236444.check models[7]! input0 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix021111.fits (by decide +kernel)

def input1 : Chunk := ⟨0,
      wordBlock 24 24 0x94ecadb910f6ccc15b06354908e8d21153a451ed64a86d12c45689255ad925aae126b54149ed226c5b236e0b0b90ed6c935a4cb46c95b46ca5d8364ed8865626b6b14a3d2a935a5c⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified1 : cubeModes.m354380.check models[7]! input1 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix02112.fits (by decide +kernel)

def input2 : Chunk := ⟨0,
      wordBlock 24 25 0x94ecadb8344eb910f6cc5323ccc15b06354908e8d21153a42ac79251ed64706a64c45689255ad926b54149ed224b48c26c5b236e0b0b935384b46c95d8364ed8865626b6b14a3d2a935a5c⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified2 : cubeModes.m354326.check models[7]! input2 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix02112.fits (by decide +kernel)

def groups : List ChunkGroup := [⟨cubeModes.m236444,[input0]⟩,⟨cubeModes.m354380,[input1]⟩,⟨cubeModes.m354326,[input2]⟩]

theorem checked : groups.all (fun g => g.check models[7]!) = true := by
  simp [groups,ChunkGroup.check,verified0,verified1,verified2]

theorem span236444 : cubeModes.m236444.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input0 verified0)

theorem span354380 : cubeModes.m354380.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input1 verified1)

theorem span354326 : cubeModes.m354326.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input2 verified2)

end Seven.GateBits.cubeRows51
