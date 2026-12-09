module

public import Draft.Core.PinWeakening

@[expose] public section

/-!
# The arc set after a family of pins

An arc survives from the original graph precisely when it is not one of
the selected old keys. The other arcs are exactly the two signed contacts
of each selected physical arm.
-/

namespace Seven.ArcPin

open Finset

/-- All selected old arcs, with vertex names as in the graph H′. -/
def oldArcs (ps : List ArcPin) : ArcSet := ps.toFinset.image old

/-- The added arcs, still carrying the original names of the arms. -/
def newArcs (ps : List ArcPin) : ArcSet := ps.toFinset.biUnion arcs

@[simp] theorem oldArcs_cons (p : ArcPin) (ps : List ArcPin) :
    oldArcs (p :: ps) = insert p.old (oldArcs ps) := by simp [oldArcs]

@[simp] theorem newArcs_cons (p : ArcPin) (ps : List ArcPin) :
    newArcs (p :: ps) = p.arcs ∪ newArcs ps := by simp [newArcs]

theorem mem_oldArcs {ps : List ArcPin} {e : ℕ × ℕ} :
    e ∈ oldArcs ps ↔ ∃ p ∈ ps, p.old = e := by simp [oldArcs]

theorem mem_newArcs {ps : List ArcPin} {e : ℕ × ℕ} :
    e ∈ newArcs ps ↔ ∃ p ∈ ps, e ∈ p.arcs := by simp [newArcs]

/-- Closed form for the entire H″ after the selected independent pins. -/
theorem expandAll_eq (ps : List ArcPin) {H : ArcSet} (ind : ps.Pairwise Independent)
    (placed : ∀ p ∈ ps, p.old ∈ H) : expandAll ps H = (H \ oldArcs ps) ∪ newArcs ps := by
  induction ps generalizing H with
  | nil => simp [expandAll, oldArcs, newArcs]
  | cons p ps ih =>
    obtain ⟨head, tail⟩ := List.pairwise_cons.1 ind
    have active := placed p List.mem_cons_self
    have useTail (q : ArcPin) (hq : q ∈ ps) : q.old ∈ p.expand H := by
      rw [expand, ite_eq_left active]
      exact mem_union_left _ (mem_erase.2
        ⟨(head q hq).old.symm, placed q (List.mem_cons_of_mem _ hq)⟩)
    have dis : Disjoint p.arcs (oldArcs ps) := by
      apply disjoint_left.2
      intro e he key
      obtain ⟨q, hq, rfl⟩ := mem_oldArcs.1 key
      exact (head q hq).second he
    have remaining : H.erase p.old \ oldArcs ps = H \ insert p.old (oldArcs ps) := by
      ext e
      simp only [mem_erase, mem_sdiff, mem_insert, not_or]
      tauto
    change expandAll ps (p.expand H) = _
    rw [ih tail useTail, expand, ite_eq_left active, union_sdiff_distrib,
      sdiff_eq_self_of_disjoint dis, remaining, oldArcs_cons, newArcs_cons, union_assoc]

/-- Read off all prescribed retained legs in any map of the assembled
pinned graph, regardless of the order in which the arms were inserted. -/
theorem qmap_expandAll_iff (ps : List ArcPin) {H : ArcSet} {f : ℕ → Fin 7}
    (ind : ps.Pairwise Independent) (placed : ∀ p ∈ ps, p.old ∈ H) :
    QMap (expandAll ps H) f ↔ QMap (H \ oldArcs ps) f ∧ ∀ p ∈ ps, QMap p.arcs f := by
  rw [expandAll_eq ps ind placed, qmap_union]
  apply and_congr_right
  intro _
  constructor
  · intro hf p hp
    exact hf.mono fun e he => mem_newArcs.2 ⟨p,hp,he⟩
  · intro all e he
    obtain ⟨p,hp,ep⟩ := mem_newArcs.1 he
    exact all p hp e ep

end Seven.ArcPin
