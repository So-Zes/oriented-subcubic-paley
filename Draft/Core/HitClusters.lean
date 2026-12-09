module

public import Draft.Core.PinWeakening

@[expose] public section

/-!
# The effective element of a cluster

A single effective mark or conversion gives a map of the cluster with that
one operation performed. Apply the other independent operations to that map,
then pull back obstructions to prove that the whole pinned graph maps.
-/

namespace Seven

open Finset

namespace ArcPin

private theorem fresh_tail {p : ArcPin} {ps : List ArcPin} {A : ArcSet}
    (ind : ∀ q ∈ ps, Independent p q) (fresh : ∀ q ∈ p :: ps, q.middle ∉ supp A) :
    ∀ q ∈ ps, q.middle ∉ supp (p.expand A) := by
  intro q hq
  exact p.fresh_after (fresh q (List.mem_cons_of_mem p hq)) (ind q hq).middle.symm

/-- It suffices to choose distinct fresh arms before changing any arcs. -/
theorem fresh_of_independent (ps : List ArcPin) {A : ArcSet}
    (ind : ps.Pairwise Independent) (fresh : ∀ p ∈ ps, p.middle ∉ supp A) : Fresh ps A := by
  induction ps generalizing A with
  | nil => trivial
  | cons p ps ih =>
    obtain ⟨sp, ss⟩ := List.pairwise_cons.1 ind
    exact ⟨fresh p List.mem_cons_self, ih ss (fresh_tail sp fresh)⟩

theorem maps_all (ps : List ArcPin) {A : ArcSet} (fresh : Fresh ps A) (maps : Maps A) :
    Maps (expandAll ps A) := by
  induction ps generalizing A with
  | nil => exact maps
  | cons p ps ih => exact ih fresh.2 (p.maps_expand fresh.1 maps)

/-- Move the selected effective operation to the front, then extend its map
through all other operations, including those outside this cluster. -/
theorem maps_all_of_effective (ps : List ArcPin) {A : ArcSet} {hit : ArcPin}
    (ind : ps.Pairwise Independent) (fresh : ∀ p ∈ ps, p.middle ∉ supp A)
    (member : hit ∈ ps) (maps : Maps (hit.expand A)) : Maps (expandAll ps A) := by
  induction ps generalizing A with
  | nil => exact (List.not_mem_nil member).elim
  | cons p ps ih =>
    obtain ⟨sp, ss⟩ := List.pairwise_cons.1 ind
    have ft := fresh_tail sp fresh
    rcases List.mem_cons.1 member with eq | mem
    · subst hit
      exact maps_all ps (fresh_of_independent ps ss ft) maps
    · have sep := sp hit mem
      have fp := hit.fresh_after (fresh p List.mem_cons_self) sep.middle
      have nextMap := p.maps_expand fp maps
      rw [expand_commute sep] at nextMap
      exact ih ss ft mem nextMap

/-- For a converted run the two contacts have the same sense and effectiveness
is tested by deleting the run arc. For a mark it is tested by inserting the
prescribed two-edge path. -/
def Effective (p : ArcPin) (C : ArcSet) : Prop :=
  if p.fromLeft = p.fromRight then Maps (C.erase p.old) else Maps (p.expand C)

theorem Effective.maps {p : ArcPin} {C : ArcSet} (good : p.Effective C)
    (fresh : p.middle ∉ supp C) : Maps (p.expand C) := by
  by_cases same : p.fromLeft = p.fromRight
  · exact p.maps_converted fresh same (by simpa [Effective, same] using good)
  · simpa [Effective, same] using good

end ArcPin

/-- Proposition 13.2. If every obstruction of the augmented graph belongs
to a cluster hit at an effective mark or run, the smaller pinned graph maps. -/
theorem CoreFailure.maps_of_effective_hits {n G} (h : CoreFailure n G)
    (smallMaps : Stmt.ObstructionTheorem) (noMap : Stmt.ObstructionNoMap) (close : RecloseBeta)
    (ps : List ArcPin) (H : ArcPin.ArcSet) (ind : ps.Pairwise ArcPin.Independent)
    (fresh : ∀ p ∈ ps, p.middle ∉ supp H) (o : Oriented (ArcPin.expandAll ps H))
    (d : Subcubic (ArcPin.expandAll ps H))
    (small : (supp (ArcPin.expandAll ps H)).card < (supp G).card)
    (hit : ∀ T ⊆ H, Obstruction T → ∃ C ⊆ H, T ⊆ C ∧ ∃ p ∈ ps, p.Effective C) :
    Maps (ArcPin.expandAll ps H) := by
  apply h.maps_pin_clusters smallMaps noMap close ps H
    (ArcPin.fresh_of_independent ps ind fresh) o d small
  intro T ht ot
  obtain ⟨C, ch, tc, p, hp, good⟩ := hit T ht ot
  have fc (q : ArcPin) (hq : q ∈ ps) : q.middle ∉ supp C :=
    fun hqC => fresh q hq (supp_mono ch hqC)
  exact ⟨C, tc, ArcPin.maps_all_of_effective ps ind fc hp (good.maps (fc p hp))⟩

end Seven
