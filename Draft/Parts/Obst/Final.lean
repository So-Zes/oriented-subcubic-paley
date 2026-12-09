module

public import Draft.Parts.Obst.CubicStep
public import Draft.Parts.Tables.O_K4
public import Draft.Parts.Tables.O_Prism
public import Draft.Parts.Tables.O_Chain3

@[expose] public section

/-!
# Theorem S and checkpoint C, with the tables
-/
namespace Seven.Obst
open Seven Seven.Tables

theorem cubicStep : CubicStep := cubicStep_of k4Table prismTable chain3Table threeSumUniversal

/-- Theorem S -/
theorem obstructionTheorem : Stmt.ObstructionTheorem := obstruction_theorem_of mixedStep cubicStep

/-- checkpoint C -/
theorem checkpointC : Stmt.CheckpointC := checkpointC_of_S obstructionTheorem

end Seven.Obst
