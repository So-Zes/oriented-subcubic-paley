module

public import Draft.Core.LegPositions
public import Draft.Core.SelectedPairs

@[expose] public section

/-!
# Positions of the actual moves at each selected cut

A single marked arm is based in the ordinary prefix of a truncation.
Paired marks are either its one chosen run or are wholly earlier and
start at the leaf. In a full cut the full-run alternatives apply.
-/

namespace Seven.LegCut

open Finset

variable {G : ArcPin.ArcSet} {K : Finset ℕ} {u w : ℕ} {mid : List ℕ} {branch : Option (ℕ × ℕ)}
  {legs : TreeLegs G K u w mid branch} {girth : Girth5 G}
local notation "N" => u :: (mid ++ [w])
local notation "P" => legs.runIndex girth

private theorem anchor_arms (sel : (P).Selection) {e : ℕ × ℕ} (anchor : sel.anchor=some e) :
    e ∈ ArmZone.pairs G (arms sel) := by
  obtain ⟨_,a,b⟩ := mem_filter.1 (show e ∈ legPairs G K N from (sel.anchor_spec anchor).1)
  have edge := (mem_filter.1 (show e ∈ legPairs G K N from (sel.anchor_spec anchor).1)).1
  exact mem_filter.2 ⟨edge,(mem_arms sel _).2 ⟨a,Or.inr ⟨e,anchor,Or.inl rfl⟩⟩,
    (mem_arms sel _).2 ⟨b,Or.inr ⟨e,anchor,Or.inr rfl⟩⟩⟩

/-- A single-key mark is never created just by including one of the two distinguished arms. -/
theorem ordinary_base {sel : (P).Selection} (C : MoveCatalog G K (sites sel) (arms sel)) (o : Oriented G)
    {m : LegMove} (hm : m ∈ C.family.moves) (single : m.first=m.last) :
    sel.baseSite ((N).idxOf m.firstSite) ∧ m.firstSite=m.lastSite := by
  have M := C.family.valid m hm
  obtain ⟨key,owner,_⟩ := C.names m hm
  have ordinary : m.first ∈ ArmZone.singles G (sites sel) (arms sel) := by
    rcases ArmZone.mem_keys.1 key with h | pair
    · exact h.2
    · exact False.elim (o.ne_of_nb (Nb.of_mem (mem_filter.1 pair).1) single)
  obtain ⟨arm,⟨z,_,only⟩,isolated⟩ := ArmZone.mem_singles.1 ordinary
  rcases M.shape with ⟨_,owners,_,_,star⟩ | ⟨run,_,_⟩
  · refine ⟨?_,owners⟩
    obtain ⟨_,base | added⟩ := (mem_arms sel m.first).1 arm
    · obtain ⟨i,hi,atBase,near⟩ := base
      have same := (only i ⟨(mem_sites sel _).2 ⟨hi,sel.base_deleted atBase⟩,near⟩).trans
        (only m.firstSite ⟨owner,star.nb₁⟩).symm
      exact same ▸ atBase
    · obtain ⟨e,anchor,first | last⟩ := added
      · obtain ⟨arc,_,hb⟩ := mem_filter.1 (anchor_arms sel anchor)
        exact False.elim (isolated _ hb (first.symm ▸ Nb.of_mem arc))
      · obtain ⟨arc,ha,_⟩ := mem_filter.1 (anchor_arms sel anchor)
        exact False.elim (isolated _ ha (last.symm ▸ Nb.of_mem' arc))
  · exact False.elim (o.ne_of_nb (Nb.of_mem run.middle) single)

/-- The two unnormalized slot indices of a run are exactly those recorded by its physical middle key. -/
theorem pair_indices {sel : (P).Selection} (C : MoveCatalog G K (sites sel) (arms sel)) (ctx : TreeContext G K)
    (d : Subcubic G) (clean : NoGoodRun G K) {m : LegMove} (hm : m ∈ C.family.moves) (paired : m.first≠m.last) :
    let e := (m.first,m.last)
    sel.marked e ∧ (P).lo e = min ((N).idxOf m.firstSite) ((N).idxOf m.lastSite) ∧
      (P).hi e = max ((N).idxOf m.firstSite) ((N).idxOf m.lastSite) := by
  obtain ⟨key,first,last⟩ := C.names _ hm
  have hp := (ArmZone.mem_keys.1 key).resolve_left (fun h => paired h.1)
  have placement := selected_pair sel ctx d clean hp
  rcases (C.family.valid _ hm).shape with ⟨eq,_⟩ | ⟨run,_,_⟩
  · exact False.elim (paired eq)
  · obtain ⟨_,a,b⟩ := legs.route.reported_sites ((mem_sites sel _).1 first).1 ((mem_sites sel _).1 last).1
      run clean ctx.oriented d ctx.tree
    refine ⟨placement,?_,?_⟩
    · change min ((N).idxOf (armOwner G N m.first)) ((N).idxOf (armOwner G N m.last)) = _
      rw [a,b]
    · change max ((N).idxOf (armOwner G N m.first)) ((N).idxOf (armOwner G N m.last)) = _
      rw [a,b]

/-- A branch has all three original neighbours inside the tree, hence no arm is placed there. -/
theorem avoid_branch {sel : (P).Selection} (C : MoveCatalog G K (sites sel) (arms sel)) {m : LegMove}
    (hm : m ∈ C.family.moves) {b q : ℕ} (atBranch : branch=some (b,q)) : m.firstSite≠b ∧ m.lastSite≠b := by
  have h := atBranch ▸ legs.shape
  have choice : TreeBranch G K b := h.2.2.2.2.1
  obtain ⟨x,hx,y,hy,z,hz,star⟩ := choice
  have clear {a : ℕ} (out : a ∉ K) {t : ℕ} (near : Nb G a t) : t≠b := by
    intro eq
    rcases (star.nb a).1 (eq ▸ near.symm) with hit | hit | hit
    · exact out (hit.symm ▸ hx)
    · exact out (hit.symm ▸ hy)
    · exact out (hit.symm ▸ hz)
  rcases (C.family.valid m hm).shape with ⟨_,same,_,away,st⟩ | ⟨run,_,_⟩
  · exact ⟨clear away st.nb₁,same ▸ clear away st.nb₁⟩
  · exact ⟨clear run.leftOut run.left,clear run.rightOut run.right⟩

end Seven.LegCut
