module

public import Draft.Core.Induction
public import Draft.Parts.Arcs.Patch

@[expose] public section

/-!
# Pulling an obstruction back through the pins

Pinning a mark and converting a run both replace an arc by two arcs with
a fresh common endpoint. At an obstruction the pivot of Theorem S allows
replacing this endpoint by the old arc. This construction restricts to each
subgraph, which lets the mappability of the affected cluster exclude the
original obstruction.
-/

namespace Seven

open Finset

/-- The reclosure consequence of the S2 pivot. In a member of the list, a
vertex with at most these two neighbours is a β end. Closing its pair by
the directed arc between the two prescribed endpoints gives another member. -/
def RecloseBeta : Prop :=
  ∀ (S : Finset (ℕ × ℕ)), Obstruction S → ∀ z ∈ supp S, ∀ a b : ℕ, a ≠ b →
    (∀ w, Nb S z w → w = a ∨ w = b) → Obstruction (insert (a, b) (del S {z}))

/-- A mark or run arc, the new arm, and the senses of its two contacts.
A true sense points from the old endpoint to the new arm. -/
structure ArcPin where
  left : ℕ
  right : ℕ
  middle : ℕ
  fromLeft : Bool
  fromRight : Bool
  distinct : left ≠ right
deriving DecidableEq

namespace ArcPin

abbrev ArcSet := Finset (ℕ × ℕ)

def old (p : ArcPin) := (p.left, p.right)

def leg (a z : ℕ) (s : Bool) : ℕ × ℕ := if s then (a,z) else (z,a)

def arcs (p : ArcPin) : ArcSet :=
  {leg p.left p.middle p.fromLeft, leg p.right p.middle p.fromRight}

def expand (p : ArcPin) (A : ArcSet) : ArcSet :=
  if p.old ∈ A then A.erase p.old ∪ p.arcs else A

theorem touches {p : ArcPin} {e : ℕ × ℕ} (he : e ∈ p.arcs) :
    e.1 = p.middle ∨ e.2 = p.middle := by
  simp only [arcs, mem_insert, mem_singleton] at he
  rcases he with rfl | rfl
  · cases p.fromLeft <;> simp [leg]
  · cases p.fromRight <;> simp [leg]

theorem neighbours {p : ArcPin} {w : ℕ} (h : Nb p.arcs p.middle w) :
    w = p.left ∨ w = p.right := by
  cases p with
  | mk l r z s t d =>
    cases s <;> cases t <;> simp [Nb, arcs, leg] at h <;> grind

theorem expand_mono (p : ArcPin) {A B : ArcSet} (sub : A ⊆ B) : p.expand A ⊆ p.expand B := by
  by_cases ha : p.old ∈ A
  · simpa only [expand, ite_eq_left ha, ite_eq_left (sub ha)] using
      union_subset_union_left (t := p.arcs) (erase_subset_erase _ sub)
  by_cases hb : p.old ∈ B
  · simp only [expand, ite_eq_right ha, ite_eq_left hb]
    exact fun e he => mem_union_left _ (mem_erase.2 ⟨fun eq => ha (eq ▸ he), sub he⟩)
  · simpa only [expand, ite_eq_right ha, ite_eq_right hb] using sub

/-- Reclose a used middle vertex. If it does not occur, the same obstruction
already lies in the graph before the operation. -/
theorem pull (p : ArcPin) (close : RecloseBeta) {A S : ArcSet}
    (fresh : p.middle ∉ supp A) (sub : S ⊆ p.expand A) (bad : Obstruction S) :
    ∃ T ⊆ A, Obstruction T ∧ S ⊆ p.expand T := by
  by_cases used : p.old ∈ A
  · rw [expand, ite_eq_left used] at sub
    have kept : del S {p.middle} ⊆ A.erase p.old := by
      intro e he
      obtain ⟨hs, h₁, h₂⟩ := mem_del.1 he
      rcases mem_union.1 (sub hs) with old | new
      · exact old
      · rcases touches new with eq | eq
        · exact (h₁ (mem_singleton.2 eq)).elim
        · exact (h₂ (mem_singleton.2 eq)).elim
    by_cases hz : p.middle ∈ supp S
    · have contacts (w : ℕ) (h : Nb S p.middle w) : w = p.left ∨ w = p.right := by
        rcases nb_union.1 (h.mono sub) with old | new
        · exact (fresh (supp_mono (erase_subset _ _) old.left_mem)).elim
        · exact neighbours new
      have reclosed := close S bad p.middle hz p.left p.right p.distinct contacts
      refine ⟨insert p.old (del S {p.middle}), insert_subset used (kept.trans (erase_subset _ _)),
        reclosed, ?_⟩
      rw [expand, ite_eq_left (mem_insert_self _ _)]
      intro e he
      rcases mem_union.1 (sub he) with old | new
      · obtain ⟨hne, ha⟩ := mem_erase.1 old
        have h₁ : e.1 ≠ p.middle := fun eq => fresh (eq ▸ fst_mem_supp ha)
        have h₂ : e.2 ≠ p.middle := fun eq => fresh (eq ▸ snd_mem_supp ha)
        exact mem_union_left _ (mem_erase.2 ⟨hne, mem_insert_of_mem (mem_del.2
          ⟨he, fun m => h₁ (mem_singleton.1 m), fun m => h₂ (mem_singleton.1 m)⟩)⟩)
      · exact mem_union_right _ new
    · rw [del_eq_self (A := S) (X := {p.middle}) (disjoint_singleton_right.2 hz)] at kept
      have no : p.old ∉ S := fun he => notMem_erase _ _ (kept he)
      exact ⟨S, kept.trans (erase_subset _ _), bad, by simp [expand, no]⟩
  · rw [expand, ite_eq_right used] at sub
    have no : p.old ∉ S := fun he => used (sub he)
    exact ⟨S, sub, bad, by simp [expand, no]⟩

/-- Apply the selected pins in their given order. -/
def expandAll (ps : List ArcPin) (A : ArcSet) : ArcSet :=
  ps.foldl (fun B p => p.expand B) A

/-- Each arm must be fresh at the time of its insertion. The old endpoints
may be shared by several pins. -/
def Fresh : List ArcPin → ArcSet → Prop
  | [], _ => True
  | p :: ps, A => p.middle ∉ supp A ∧ Fresh ps (p.expand A)

theorem expandAll_mono (ps : List ArcPin) {A B : ArcSet} (sub : A ⊆ B) :
    expandAll ps A ⊆ expandAll ps B := by
  induction ps generalizing A B with
  | nil => exact sub
  | cons p ps ih => exact ih (p.expand_mono sub)

/-- Every obstruction after a sequence of pins lies in the expansion of an
obstruction present before the pins were applied. -/
theorem pull_all (close : RecloseBeta) (ps : List ArcPin) {A S : ArcSet}
    (fresh : Fresh ps A) (sub : S ⊆ expandAll ps A) (bad : Obstruction S) :
    ∃ T ⊆ A, Obstruction T ∧ S ⊆ expandAll ps T := by
  induction ps generalizing A with
  | nil => exact ⟨S, sub, bad, Finset.Subset.rfl⟩
  | cons p ps ih =>
    obtain ⟨U, hu, ou, su⟩ := ih fresh.2 sub
    obtain ⟨T, ta, ot, ut⟩ := p.pull close fresh.1 hu ou
    exact ⟨T, ta, ot, su.trans (expandAll_mono ps ut)⟩

end ArcPin

/-- The graph-theoretic implication of the hit lemma, Proposition 13.2.
It is enough to show that the pins make the cluster of every old obstruction
mappable. Theorem S is applied at the strictly smaller resulting graph. -/
theorem CoreFailure.maps_pin_clusters {n G} (h : CoreFailure n G)
    (smallMaps : Stmt.ObstructionTheorem) (noMap : Stmt.ObstructionNoMap)
    (close : RecloseBeta) (ps : List ArcPin) (H : ArcPin.ArcSet)
    (fresh : ArcPin.Fresh ps H) (o : Oriented (ArcPin.expandAll ps H))
    (d : Subcubic (ArcPin.expandAll ps H))
    (small : (supp (ArcPin.expandAll ps H)).card < (supp G).card)
    (hit : ∀ T ⊆ H, Obstruction T → ∃ C, T ⊆ C ∧ Maps (ArcPin.expandAll ps C)) :
    Maps (ArcPin.expandAll ps H) := by
  apply h.map_smaller smallMaps o d small
  intro S hs ob
  obtain ⟨T, ht, ot, inside⟩ := ArcPin.pull_all close ps fresh hs ob
  obtain ⟨C, tc, maps⟩ := hit T ht ot
  exact noMap S ob (maps.mono (inside.trans (ArcPin.expandAll_mono ps tc)))

end Seven
