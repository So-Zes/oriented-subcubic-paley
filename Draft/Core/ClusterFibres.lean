module

public import Draft.Core.ParallelMarks
public import Draft.Core.InducedClusters

@[expose] public section

/-!
# Each clustered shore arc has exactly one physical move

A vertex of an obstruction has at least two neighbours in that obstruction.
If it has only two slots in the exterior, then every ambient neighbour
already belongs to its obstruction star. A repeated shore arc uses two
thin endpoints, so it cannot even meet the support of an obstruction.
-/

namespace Seven

open Finset

private theorem neighbourhood_full {H S : ArcPin.ArcSet} (bad : Obstruction S) (sub : S ⊆ H)
    (o : Oriented H) {u w : ℕ} (inside : u ∈ supp S) (thin : deg H u ≤ 2) (edge : Nb H u w) :
    Nb S u w := by
  have pair : ∃ a b, a ≠ b ∧ Nb S u a ∧ Nb S u b := by
    rcases bad.inner u inside with ⟨a,b,_,ab,_,_,ua,ub,_⟩ | ⟨a,b,_,_,ab,_,_,_,ua,ub,_⟩
    exacts [⟨a,b,ab,ua,ub⟩,⟨a,b,ab,ua,ub⟩]
  obtain ⟨a,b,ab,ua,ub⟩ := pair
  rcases (nb_of_two o thin ab (ua.mono sub) (ub.mono sub) w).1 edge with rfl | rfl
  exacts [ua,ub]

namespace MoveFamily

variable {G S : ArcPin.ArcSet} {K X : Finset ℕ} (F : MoveFamily G K X) {m t : LegMove}

theorem parallel_outside (hm : m ∈ F.moves) (ht : t ∈ F.moves) (ne : m ≠ t) (same : m.old = t.old)
    (o : Oriented G) (d : Subcubic G) (legal : Oriented F.graph) (bad : Obstruction S) (sub : S ⊆ F.graph) :
    m.left ∉ supp S ∧ m.right ∉ supp S := by
  obtain ⟨tl,tr⟩ := F.parallel hm ht ne same o legal
  have dl : deg F.graph m.left ≤ 2 := by have h := d m.left; omega
  have dr : deg F.graph m.right ≤ 2 := by have h := d m.right; omega
  have key : m.old ∈ F.graph := mem_union_right _ (mem_image_of_mem LegMove.old hm)
  have joined : Nb F.graph m.right m.left := Nb.of_mem key
  exact ⟨fun h => bad.no_two_slots sub legal dl dr (neighbourhood_full bad sub legal h dl joined.symm),
    fun h => bad.no_two_slots sub legal dr dl (neighbourhood_full bad sub legal h dr joined)⟩

/-- Applies also when the cluster includes a closing arc outside its only
obstruction, and to arbitrary orientations of a complete bipartite cluster. -/
theorem unique_cluster_move (hm : m ∈ F.moves) (ht : t ∈ F.moves) (same : m.old = t.old)
    (o : Oriented G) (d : Subcubic G) (legal : Oriented F.graph) {i : InducedClusters.Index F.graph}
    (key : m.old ∈ InducedClusters.cluster i) : m = t := by
  by_contra ne
  obtain ⟨S,sub,bad,sites⟩ := InducedClusters.site_witness i
  have included : m.right ∈ supp S := sites.symm ▸ (mem_inside.1 key).2.1
  exact (F.parallel_outside hm ht ne same o d legal bad sub).2 included

end MoveFamily
end Seven
