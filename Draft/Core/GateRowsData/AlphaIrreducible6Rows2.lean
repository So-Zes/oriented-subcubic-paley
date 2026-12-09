module

public import Draft.Core.GateRowsData.Suffix21211
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.AlphaIrreducible6Modes
public import Draft.Core.GateRowsData.AlphaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.AlphaIrreducible6Rows2

def input0 : Chunk := ⟨15,
      wordBlock 15 42 0x1d4456f2cd19a4435b1b1b46890f25686d544eaa41636ae265cdac12b8db33486695ce44c2d5c2d3b8cc5698d1b1ba670e7086e641d31ba8ca0eb447aa22d4c8636ae241d2650dea891748b0b5e320⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : AlphaIrreducible6Modes.m778.check models[1]! input0=true := by
  apply ModeRow.check_shared (columns := Suffix21211.fits)
  all_goals decide +kernel

def input1 : Chunk := ⟨17,
      wordBlock 15 48 0x77456442c8d31b46890e245c4ab9b2749cea45dda3c95a09d436a9905d20c12b85a70b6636ccad39c8982f30b570b4e669d4cbb8c77335316a74d508b9c5827b1ba6732cea39dca87ad11eb8c57357143668ea1bd5122e916320⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : AlphaIrreducible6Modes.m778.check models[1]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix21211.fits)
  all_goals decide +kernel

def input2 : Chunk := ⟨21,
      wordBlock 15 44 0x7491513ae265d20c24785a71486323cad39a433b4eb23616ae169d4cbaa37719417aa94dc55b8d982d7095e2b4ce659d45855b8837320ea3288f54c8b8c5847b1836360636ae24286f5448ba4585af1906691⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : AlphaIrreducible6Modes.m778.check models[1]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix21211.fits)
  all_goals decide +kernel

def input3 : Chunk := ⟨22,
      wordBlock 15 48 0xba52f6b2a675cccba23823b0ace548cec5a40f4ad6b636368ced1c4ab9b27768f25686d5320a9b354830b4e290c6d99a43591b09e616ae669d4cbb8c773344aea62d4e9aa1154a6e7160b5c540e20f143668e7121437b0b5e320⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : AlphaIrreducible6Modes.m778.check models[1]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix21211.fits)
  all_goals decide +kernel

def input4 : Chunk := ⟨24,
      wordBlock 15 50 0x2e94ba837b4549d2a235d05ba238c175acba91a09d4c82a26544eac9d7133191e569cd219c8b3b4e8907306e669d51d05ea0d744d6a845529c2578a831a36374ce659d45855b1ab7086e20dd31bba3aa0b74570af6711636ae241d266320⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : AlphaIrreducible6Modes.m778.check models[1]! input4=true := by
  apply ModeRow.check_shared (columns := Suffix21211.fits)
  all_goals decide +kernel

theorem span778 : AlphaIrreducible6Modes.m778.Ranked models[1]! AlphaPrefixes.p31 7 12 :=
  (((ModeRow.Ranked.leaf (j:=7) (ids:=AlphaPrefixes.p31) input0 (by decide +kernel) h0).append (ModeRow.Ranked.leaf (j:=8) (ids:=AlphaPrefixes.p31) input1 (by decide +kernel) h1)).append ((ModeRow.Ranked.leaf (j:=9) (ids:=AlphaPrefixes.p31) input2 (by decide +kernel) h2).append ((ModeRow.Ranked.leaf (j:=10) (ids:=AlphaPrefixes.p31) input3 (by decide +kernel) h3).append (ModeRow.Ranked.leaf (j:=11) (ids:=AlphaPrefixes.p31) input4 (by decide +kernel) h4))))


end Seven.GateBits.AlphaIrreducible6Rows2
