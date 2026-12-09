module

public import Draft.Core.ForkLocalPositions
public import Draft.Core.OpenCoordinates

@[expose] public section

/-! # The completed moves and ordinary sites on one side of the fork -/

namespace Seven.LegCut

open Finset InducedClusters PathWord MoveFamily.Choices

variable {G : ArcPin.ArcSet} {K : Finset ℕ} {u w : ℕ} {mid : List ℕ} {br : Option (ℕ × ℕ)}
    {legs : TreeLegs G K u w mid br} {girth : Girth5 G} {sel : (legs.runIndex girth).Selection}
variable (T : MoveCatalog G K (sites sel) (arms sel)) (ctx : TreeContext G K) (d : Subcubic G)
    (clean : NoGoodRun G K) (hK : K ⊆ supp G) (oH : Oriented T.family.graph) (dH : Subcubic T.family.graph)
    (same : SameSupport T.family.graph) {ps : List ArcPin} (C : T.family.Choices ps)
local notation "v" => atIndex sel
local notation "V" => sites sel
local notation "R" => reduction T ctx d clean hK oH dH same

include ctx d clean in
theorem before_fork {n D b : ℕ} (failure : CoreFailure n G) (S : Stmt.ObstructionTheorem) (ends : ShortAfterErase)
    (range : sel.range=.fork D b) {i : ℕ} (lo : 0 < i) (hi : i<b)
    (skip : ∀ e ∈ leftRuns (T:=T) C b, i≠highSite sel e) : OrdinaryAt (T:=T) C i := by
  have extent := fork_extent range
  have bounds := fork_indices range
  refine ⟨by rw [range]; trivial,fun z whereAt => regular_between T ctx d clean C failure S ends lo (by omega) ?_ whereAt⟩
  intro e run
  rcases fork_split T ctx d clean C range run with left | right | span
  · exact ⟨by omega,skip e (mem_filter.2 ⟨run,left.2⟩)⟩
  · omega
  · obtain ⟨first,last⟩ := spans_iff.1 span
    omega

theorem final_fork_mark {n D b : ℕ} (ok : (R).Admissible ps) (failure : CoreFailure n G) (S : Stmt.ObstructionTheorem)
    (ends : ShortAfterErase) (range : sel.range=.fork D b) (lo : 1 < b)
    (skip : ∀ e ∈ leftRuns (T:=T) C b, b-1≠highSite sel e) {a : ℕ} (here : Interior G V (v (b-1)) a) : a ∈ C.arms := by
  have size := fork_extent range
  have bounds := fork_indices range
  have ordinary := before_fork T ctx d clean C failure S ends range (by omega : 0<b-1) (by omega) skip
  have edge : Nat.dist (b-1) b=1 := by rw [Nat.dist_eq_sub_of_le (Nat.sub_le ..)]; omega
  obtain ⟨forbidden,off⟩ := fork_barrier (sel:=sel) ctx range (i:=b-1) (by omega) edge
  exact marked_at_barrier T ctx d clean hK oH dH same C ok (by omega) ordinary.1 forbidden off here (ordinary.2 _ here)

end Seven.LegCut
