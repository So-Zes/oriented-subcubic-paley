module

public import Draft.Core.GateRowsData.Suffix32111
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.BetaIrreducible29Modes
public import Draft.Core.GateRowsData.BetaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.BetaIrreducible29Rows34

def input0 : Chunk := ⟨346,
      wordBlock 18 45 0xdb93559d95c445a56f5274d846f615bd8910bba539069583459d2f30a8d9a2cb42e358d0eb1a4e1193d615a07730a9d4c0f611ad85736302d8c17674c2d404d71139414ea1c5a06b3366d5c47611d2d0a8b5aa35e4ce5023a8753c2e4f5995673561135713⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : BetaIrreducible29Modes.m844.check models[3]! input0=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input1 : Chunk := ⟨347,
      wordBlock 18 50 0x3a86d5676573515d945a56d6c455b5696d5ccc2b73266cca035033d41cf5234d49d35280d856f6280d9d24bba539328e54a3aa3558d459d2f30a8d4bc4b42e2ee8938464f585674c5a1173362d856b6285d9a34b5a92ee84d7914f589584359d2b3366d9d28d6334f0b93d6656111681c⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : BetaIrreducible29Modes.m844.check models[3]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input2 : Chunk := ⟨348,
      wordBlock 18 50 0x2de88db033aa30eb1b4f1953da25610159935765168405b1116c45cc0bb5033d49d35712d846f66892ee94e41a3ab355994cc2a35231d4bc4b42e2ee88d5034f0a556745a07730a9d4c0f611ad8c0b668cd9a34b429358c4e5054f0a9681acc2bb611d2d0a8b50235e4cea1d5a1135713⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : BetaIrreducible29Modes.m844.check models[3]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input3 : Chunk := ⟨349,
      wordBlock 18 47 0xda33368d0e4cd571116c1d5b1096d4ccc2b73166d40cf5073d48d35274d5c5b615bd9a2766ca39328ea8d3ab35674bd4bc761182d0b8b5063ac693846559d1674ccc2a73302d846b615cd8a14b429358c4ea1c558c558435a10b33662d408d6334f0b93c66561133281⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : BetaIrreducible29Modes.m844.check models[3]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

theorem span844 : BetaIrreducible29Modes.m844.Ranked models[3]! BetaPrefixes.p331 132 136 :=
  (((ModeRow.Ranked.leaf (j:=132) (ids:=BetaPrefixes.p331) input0 (by decide +kernel) h0).append (ModeRow.Ranked.leaf (j:=133) (ids:=BetaPrefixes.p331) input1 (by decide +kernel) h1)).append ((ModeRow.Ranked.leaf (j:=134) (ids:=BetaPrefixes.p331) input2 (by decide +kernel) h2).append (ModeRow.Ranked.leaf (j:=135) (ids:=BetaPrefixes.p331) input3 (by decide +kernel) h3)))


end Seven.GateBits.BetaIrreducible29Rows34
