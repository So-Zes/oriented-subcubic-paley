module

public import Draft.Core.LegBudget

@[expose] public section

/-! # Positions and coincidences of boundary contacts in a fork

Only the leaves can carry two different arm contacts. A forbidden run
is either spanning or joins a leaf to the position next to the branch.
All forbidden ordinary elements lie at those same four positions.
-/

namespace Seven.LegCut

open Finset

variable {G : ArcPin.ArcSet} {K : Finset ℕ} {u w : ℕ} {mid : List ℕ} {br : Option (ℕ × ℕ)}
    {legs : TreeLegs G K u w mid br} {girth : Girth5 G}
local notation "N" => u :: (mid ++ [w])
local notation "I" => legs.runIndex girth

theorem fork_indices {sel : (I).Selection} {D b : ℕ} (r : sel.range=.fork D b) :
    D=(I).length ∧ 0<b ∧ b<D ∧ ∀ z, pos sel z=(N).idxOf z := by
  cases sel with
  | full spec =>
    cases br with
    | none => contradiction
    | some branch =>
      obtain ⟨v,t⟩ := branch
      change PinRange.fork (mid.length+1) ((N).idxOf v) = .fork D b at r
      obtain ⟨rfl,rfl⟩ := PinRange.fork.inj r
      have vh := legs.shape.1
      have diff : u ≠ v := fun e => (List.nodup_cons.1 legs.route.distinct).1 (by simp [e,vh])
      have size := List.idxOf_lt_length_of_mem vh
      rw [List.idxOf_cons_ne _ diff,List.idxOf_append_of_mem vh]
      exact ⟨rfl,Nat.succ_pos _,by change mid.idxOf v+1 < mid.length+1; omega,fun _ => rfl⟩
  | left | right => contradiction

theorem same_owner {sel : (I).Selection} {x y : ℕ} (hx : x ∈ sites sel) (hy : y ∈ sites sel)
    (eq : pos sel x=pos sel y) : x=y :=
  ((pos_spec sel ((mem_sites sel _).1 hx).1).2.symm.trans (congrArg (atIndex sel) eq)).trans
    (pos_spec sel ((mem_sites sel _).1 hy).1).2

theorem pair_strict {sel : (I).Selection} (C : MoveCatalog G K (sites sel) (arms sel))
    {m : LegMove} (hm : m ∈ C.family.moves) (pair : m.first≠m.last) :
    min (pos sel m.firstSite) (pos sel m.lastSite) < max (pos sel m.firstSite) (pos sel m.lastSite) := by
  rcases (C.family.valid m hm).shape with ⟨eq,_⟩ | ⟨run,_,_⟩
  · exact False.elim (pair eq)
  · exact min_lt_max.2 fun eq => run.different_sites girth (same_owner (C.names m hm).2.1 (C.names m hm).2.2 eq)

theorem leaves_only {sel : (I).Selection} (ctx : TreeContext G K) {i a b : ℕ} (hi : i≤(I).length)
    (ha : a ∈ siteArms G (arms sel) (atIndex sel i)) (hb : b ∈ siteArms G (arms sel) (atIndex sel i))
    (distinct : a≠b) : i=0 ∨ i=(I).length := by
  by_contra! inside
  exact distinct (card_le_one.1 (one_slot sel ctx (by omega) (by omega)) a ha b hb)

theorem fork_forbidden {sel : (I).Selection} (C : MoveCatalog G K (sites sel) (arms sel)) (ctx : TreeContext G K)
    {D b : ℕ} (range : sel.range=.fork D b) {m : LegMove} (hm : m ∈ C.family.moves)
    (forbid : ¬sel.range.Allows (place sel m)) :
    place sel m=0 ∨ place sel m=D ∨ place sel m=b-1 ∨ place sel m=b+1 := by
  obtain ⟨len,_,_,_⟩ := fork_indices range
  have valid := (slots C ctx).bound m hm
  change place sel m ≤ (I).length at valid
  have profile := range_profile C
  rw [range] at profile
  have clear := profile.2 m hm
  rw [range] at forbid
  change ¬(0<place sel m ∧ place sel m<D ∧ 2≤Nat.dist (place sel m) b) at forbid
  simp only [Nat.dist] at forbid
  omega

theorem fork_run {sel : (I).Selection} (C : MoveCatalog G K (sites sel) (arms sel)) (ctx : TreeContext G K)
    (d : Subcubic G) (clean : NoGoodRun G K) {D b : ℕ} (range : sel.range=.fork D b)
    {m : LegMove} (hm : m ∈ C.family.moves) (paired : m.first≠m.last)
    (forbid : ¬ sel.range.Allows (place sel m)) :
    let lo := min (pos sel m.firstSite) (pos sel m.lastSite)
    let hi := max (pos sel m.firstSite) (pos sel m.lastSite)
    (lo=0 ∧ hi=b-1) ∨ (lo=b+1 ∧ hi=D) ∨ (lo=0 ∧ hi=D) := by
  dsimp only
  have shape := run_shape C ctx d clean hm paired
  rw [range] at shape
  have possible := fork_forbidden C ctx range hm forbid
  have placed := (places sel m).1
  have strict := pair_strict C hm paired
  obtain ⟨_,_,bd,_⟩ := fork_indices range
  rcases shape with ⟨start,near⟩ | ⟨near,last⟩ | both
  · rw [ite_eq_left start] at placed
    exact Or.inl ⟨start,by omega⟩
  · rw [ite_eq_right (by omega)] at placed
    exact Or.inr (Or.inl ⟨by omega,last⟩)
  · exact Or.inr (Or.inr both)

end Seven.LegCut
