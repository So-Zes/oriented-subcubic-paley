module

public import Draft.Core.WordSiteStars
public import Draft.Core.WordCutIndices
public import Draft.Core.MoveWords

@[expose] public section

/-! # The physical fixed contacts of a selected word

A retained tree neighbour is the branch port or the next site beyond
a cut. A retained exterior arm lies strictly beyond the first position
of the distinguished run. Inside the removed arm set, the mode catalogue
identifies residual marks, pinned middles, and open variables.
-/

namespace Seven

variable {G : ArcPin.ArcSet} {K : Finset ℕ} {u w : ℕ} {mid : List ℕ} {br : Option (ℕ × ℕ)}
local notation "N" => u :: (mid ++ [w])

theorem TreeLegs.tree_exit (legs : TreeLegs G K u w mid br) (ctx : TreeContext G K) {v z : ℕ}
    (on : v ∈ N) (inside : z ∈ K) (outside : z ∉ N) (edge : Nb G v z) : br=some (v,z) := by
  rcases List.mem_cons.1 on with rfl | later
  · exact False.elim (outside (legs.route.leaf_neighbour_mem legs.left inside edge))
  rcases List.mem_append.1 later with interior | last
  · obtain ⟨a,b,triple⟩ := triple_at_site (u:=u) (v:=w) interior
    obtain ⟨t,star,kind⟩ := legs.site_star ctx interior triple
    rcases (star.nb z).1 edge with za | zb | zt
    · exact (outside (za.symm ▸ triple.subset (by simp))).elim
    · exact (outside (zb.symm ▸ triple.subset (by simp))).elim
    · cases br with
      | none => exact ((mem_legArms.1 kind).1 (zt ▸ inside)).elim
      | some pair =>
        obtain ⟨b,p⟩ := pair
        by_cases same : v=b
        · subst b
          have eq : t=p := by simpa using kind
          rw [zt,eq]
        · have arm : t ∈ legArms G K N := by simpa only [ite_eq_right same] using kind
          exact ((mem_legArms.1 arm).1 (zt ▸ inside)).elim
  · have atEnd : v=w := List.mem_singleton.1 last
    have back : TreeRoute G K (w :: (mid.reverse ++ [u])) := by simpa using legs.route.reverse
    have seen := back.leaf_neighbour_mem legs.right inside (atEnd ▸ edge)
    exact (outside (List.mem_reverse.1 (by simpa using seen : z ∈ (u :: (mid ++ [w])).reverse))).elim

namespace LegCut

open Finset PathWord

variable {legs : TreeLegs G K u w mid br} {girth : Girth5 G} {sel : (legs.runIndex girth).Selection}
local notation "I" => legs.runIndex girth

private theorem raw_bound {v : ℕ} (on : v ∈ N) : (N).idxOf v≤(I).length := by
  have size := List.idxOf_lt_length_of_mem on
  change _ ≤ mid.length+1
  simp at size
  omega

theorem continuation (ctx : TreeContext G K) {v z : ℕ} (hv : v ∈ sites sel) (nz : z ∉ sites sel)
    (on : z ∈ N) (edge : Nb G v z) :
    ∃ k l, sel.range=.truncation k l ∧ pos sel v=l ∧ l<(I).length ∧ z=atIndex sel (l+1) := by
  obtain ⟨vN,del⟩ := (mem_sites sel _).1 hv
  have after : sel.extent<pos sel z := by
    apply Nat.lt_of_not_ge
    intro h
    exact nz ((mem_sites sel _).2 ⟨on,(sel.deleted_iff (raw_bound on)).2 h⟩)
  obtain ⟨vBound,vAt⟩ := pos_spec sel vN
  obtain ⟨zBound,zAt⟩ := pos_spec sel on
  have before : pos sel v ≤ sel.extent := sel.rank_le_extent (raw_bound vN) del
  have consecutive := (full_index sel ctx).adjacent _ vBound _ zBound (by simpa only [vAt,zAt] using edge)
  obtain ⟨k,range⟩ := sel.short_range (by omega)
  refine ⟨k,sel.extent,range,by omega,by omega,?_⟩
  rw [← show pos sel z=sel.extent+1 by omega]
  exact zAt.symm

theorem surviving_arm (ctx : TreeContext G K) {v z : ℕ} (hv : v ∈ sites sel) (outside : z ∉ K)
    (kept : z ∉ arms sel) (edge : Nb G v z) :
    ∃ k l, sel.range=.truncation k l ∧ k<pos sel v ∧ pos sel v≤l := by
  obtain ⟨vN,del⟩ := (mem_sites sel _).1 hv
  have visible : z ∈ legArms G K N := mem_legArms.2 ⟨outside,v,vN,edge.symm⟩
  have nonbase : ¬sel.baseSite ((N).idxOf v) := fun base =>
    kept ((mem_arms sel _).2 ⟨visible,Or.inl ⟨v,vN,base,edge.symm⟩⟩)
  obtain ⟨k,l,range,le,hi⟩ := sel.missed_base (raw_bound vN) del nonbase
  change k≤pos sel v at le
  refine ⟨k,l,range,lt_of_le_of_ne le ?_,hi⟩
  intro eq
  obtain ⟨a,ha,near⟩ := start_arm range
  obtain ⟨positive,small,bd,_⟩ := sel.anchor_start range
  have nv : Nb G (atIndex sel k) z := by rw [eq,(pos_spec sel vN).2]; exact edge
  have total := sel.truncation_extent range
  obtain ⟨t,_,_,x,y,star,onX,onY⟩ := interior_star sel ctx positive (by omega)
  have only {p : ℕ} (off : p ∉ K) (touch : Nb G (atIndex sel k) p) : p=t := by
    rcases (star.nb p).1 touch with rfl | rfl | hit
    · exact (off ((zone sel).sites onX)).elim
    · exact (off ((zone sel).sites onY)).elim
    · exact hit
  have same : z=a := (only outside nv).trans (only ((zone sel).outside _ ha) near).symm
  exact kept (same.symm ▸ ha)

theorem unchanged_contact (ctx : TreeContext G K) {v z : ℕ} (hv : v ∈ sites sel) (edge : Nb G v z)
    (fixed : z ∉ sites sel ∪ arms sel) :
    br=some (v,z) ∨ (∃ k l, sel.range=.truncation k l ∧ pos sel v=l ∧ l<(I).length ∧ z=atIndex sel (l+1)) ∨
    (z ∉ K ∧ ∃ k l, sel.range=.truncation k l ∧ k<pos sel v ∧ pos sel v≤l) := by
  have notSite : z ∉ sites sel := fun h => fixed (mem_union_left _ h)
  by_cases inside : z ∈ K
  · by_cases on : z ∈ N
    · exact Or.inr (Or.inl (continuation ctx hv notSite on edge))
    · exact Or.inl (legs.tree_exit ctx ((mem_sites sel _).1 hv).1 inside on edge)
  · exact Or.inr (Or.inr ⟨inside,surviving_arm ctx hv inside (fun h => fixed (mem_union_right _ h)) edge⟩)

theorem word_contact (T : MoveCatalog G K (sites sel) (arms sel)) {ps : List ArcPin} (C : T.family.Choices ps)
    (ctx : TreeContext G K) {v z : ℕ} (hv : v ∈ sites sel) (edge : Nb G v z) (off : z ∉ sites sel) :
    z ∈ C.arms ∨ (∃ p ∈ ps, p.middle=z) ∨ z ∈ C.openVariables ∨ br=some (v,z) ∨
    (∃ k l, sel.range=.truncation k l ∧ pos sel v=l ∧ l<(I).length ∧ z=atIndex sel (l+1)) ∨
    (z ∉ K ∧ ∃ k l, sel.range=.truncation k l ∧ k<pos sel v ∧ pos sel v≤l) := by
  classical
  by_cases marked : z ∈ C.arms
  · exact Or.inl marked
  apply Or.inr
  by_cases pinned : z ∈ MoveFamily.Choices.middles ps
  · obtain ⟨p,hp,eq⟩ := mem_image.1 pinned
    exact Or.inl ⟨p,List.mem_toFinset.1 hp,eq⟩
  apply Or.inr
  by_cases removed : z ∈ arms sel
  · exact Or.inl (mem_sdiff.2 ⟨removed,fun h => (mem_union.1 h).elim marked pinned⟩)
  · exact Or.inr (unchanged_contact ctx hv edge (fun h => (mem_union.1 h).elim off removed))

end LegCut
end Seven
