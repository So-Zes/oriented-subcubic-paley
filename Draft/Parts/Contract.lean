module

public import Draft.Parts.Basic

@[expose] public section

/-!
# Contract (interface file, frozen)

Each interface statement is a proposition `Stmt.xxx`.  The module that proves it ends with
`theorem xxx : Stmt.xxx`.  A module that needs it before it is proved takes a hypothesis
`(h : Stmt.xxx)`.  Statements are never changed without a new version number.

Version 1.
-/
namespace Seven.Stmt
open Seven

/-- Theorem S below order n: an oriented graph of maximum degree at most three without obstruction has a map,
if the core statement holds below n. -/
def ObstructionTheorem : Prop := ∀ (n : ℕ) (_ : Core n) (A : Finset (ℕ × ℕ)), Oriented A → Subcubic A →
  (supp A).card < n → (∀ S ⊆ A, ¬ Obstruction S) → Maps A

/-- no obstruction has a map (the easy direction, all cases) -/
def ObstructionNoMap : Prop := ∀ A : Finset (ℕ × ℕ), Obstruction A → ¬ Maps A

/-- THEOREM 1 (the centre of the proof) -/
def CoreAll : Prop := ∀ n, Core n

/-- the induction step of Theorem 1 -/
def CoreStep : Prop := ∀ n, 10 ≤ n → Core n → Core (n + 1)

/-- order at most nine: nothing to prove beyond parity (a cubic graph has even order) -/
def CoreBase : Prop := Core 10

/-- every orientation of the two cyclically four-edge-connected graphs of order eight other than exceptions, in arc-set form:
a C4C graph of order eight either has a map or is one of the bad orientations of the cube -/
def OrderEight : Prop := ∀ A : Finset (ℕ × ℕ), C4C A → (supp A).card = 8 → Maps A ∨ Obstruction A

/-- main theorem: characterization -/
def MainTheorem : Prop := ∀ {n : ℕ} (D : Fin n → Fin n → Prop), IsAsymmetric D → (∀ v, valency D v ≤ 3) →
  ((∃ f : Fin n → Fin 7, ∀ u v, D u v → paley (f u) (f v)) ↔
    ¬ ∃ S : Finset (Fin n × Fin n), Obstruction S ∧ ∀ e ∈ S, D e.1 e.2)

/-- MILESTONE A, precise form -/
def ThreeConnectedMaps : Prop := ∀ {n : ℕ} (D : Fin n → Fin n → Prop), IsAsymmetric D → (∀ v, valency D v = 3) →
  ThreeConnected D →
  (∃ f : Fin n → Fin 7, ∀ u v, D u v → paley (f u) (f v)) ∨ (∃ f : Fin n → Fin 7, ∀ u v, D u v → second (f u) (f v))

/-- MILESTONE A: three-edge-connected cubic graphs -/
def MilestoneA : Prop := ∀ {n : ℕ} (D : Fin n → Fin n → Prop), IsAsymmetric D → (∀ v, valency D v = 3) →
  (underlying D).IsEdgeConnected 3 → ∃ c : Fin n → Fin 7, IsDirectedLabelling D c

/-- MILESTONE B: maximum degree three, connected, no triangle, no K23 -/
def MilestoneB : Prop := ∀ {n : ℕ} (D : Fin n → Fin n → Prop), IsAsymmetric D → (underlying D).Connected →
  (∀ v, valency D v ≤ 3) → (underlying D).CliqueFree 3 → ¬ HasK23 (underlying D) →
  ∃ c : Fin n → Fin 7, IsDirectedLabelling D c

/-- CHECKPOINT C: the centre implies everything else -/
def CheckpointC : Prop := CoreAll → MainTheorem ∧ MilestoneA ∧ MilestoneB

end Seven.Stmt
