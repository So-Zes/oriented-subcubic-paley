module

public import Draft.Core.ArcRequest

@[expose] public section

/-!
# Excluding the middle vertices of inequality requests

Each port of a length-two request is used only once. Thus every edge at that
port other than the new path edge belongs to the original graph. A middle
vertex in an obstruction would force a square in the original graph (§6.1).
The argument is independent of the number of requested directed arcs.
-/

namespace Seven

/-- The degree-two alternative for obstruction vertices, specialized to two
prescribed possible neighbours. This is the tip-square property of a β end. -/
def ObstructionTipSquare : Prop :=
  ∀ (S : Finset (ℕ × ℕ)), Obstruction S → ∀ z ∈ supp S, ∀ a b : ℕ,
    (∀ v, Nb S z v → v = a ∨ v = b) →
    ∃ p q, p ≠ q ∧ p ≠ z ∧ q ≠ z ∧
      Nb S a p ∧ Nb S b p ∧ Nb S a q ∧ Nb S b q

/-- Description of a path introduced to express unequal colours. At either
of its ports, all the other neighbours come from G. -/
structure RequestTip (G J : Finset (ℕ × ℕ)) (z a b : ℕ) : Prop where
  distinct : a ≠ b
  neighbours : ∀ w, Nb J z w → w = a ∨ w = b
  left_old : ∀ w, w ≠ z → Nb J a w → Nb G a w
  right_old : ∀ w, w ≠ z → Nb J b w → Nb G b w

/-- An obstruction in J cannot use the interior of an inequality path. -/
theorem RequestTip.excluded {G J S : Finset (ℕ × ℕ)} {z a b : ℕ}
    (tip : RequestTip G J z a b) (ends : ObstructionTipSquare)
    (girth : Girth5 G) (sub : S ⊆ J) (bad : Obstruction S) : z ∉ supp S := by
  intro hz
  obtain ⟨p, q, pq, pz, qz, ap, bp, aq, bq⟩ :=
    ends S bad z hz a b fun w hw => tip.neighbours w (hw.mono sub)
  exact pq (girth.unique tip.distinct (tip.left_old p pz (ap.mono sub))
    (tip.right_old p pz (bp.mono sub)) (tip.left_old q qz (aq.mono sub))
    (tip.right_old q qz (bq.mono sub)))

/-- After ruling out the middle vertices, an obstruction must be made
entirely of the original arcs and the directly requested arcs. -/
theorem obstruction_in_remainder {G J D S : Finset (ℕ × ℕ)} {Z : Finset ℕ}
    (ends : ObstructionTipSquare) (girth : Girth5 G)
    (tips : ∀ z ∈ Z, ∃ a b, RequestTip G J z a b)
    (pieces : ∀ e ∈ J, e ∈ D ∨ e.1 ∈ Z ∨ e.2 ∈ Z)
    (sub : S ⊆ J) (bad : Obstruction S) : S ⊆ D := by
  have clear (z : ℕ) (hz : z ∈ Z) : z ∉ supp S := by
    obtain ⟨a, b, h⟩ := tips z hz
    exact h.excluded ends girth sub bad
  intro e he
  rcases pieces e (sub he) with old | first | last
  · exact old
  · exact False.elim (clear e.1 first (fst_mem_supp he))
  · exact False.elim (clear e.2 last (snd_mem_supp he))

/-- Theorem S can be applied before any paths are coloured: the two
obstruction lemmas suffice even for an arbitrary number of disjoint paths. -/
theorem CoreFailure.maps_requests {n G} (h : CoreFailure n G) (s : Stmt.ObstructionTheorem)
    (inner : ObstructionTipSquare) (ends : ShortAfterErase)
    {B J : Finset (ℕ × ℕ)} {Z : Finset ℕ} (e : ℕ × ℕ)
    (girth : Girth5 G) (base : B ⊆ G) (o : Oriented J) (d : Subcubic J)
    (small : (supp J).card < (supp G).card) (tips : ∀ z ∈ Z, ∃ a b, RequestTip G J z a b)
    (pieces : ∀ k ∈ J, k ∈ insert e B ∨ k.1 ∈ Z ∨ k.2 ∈ Z) : Maps J := by
  apply h.map_smaller s o d small
  intro S sub bad
  have i := obstruction_in_remainder inner girth tips pieces sub bad
  exact free_insert_of_girth ends (girth.mono base) e S i bad

/-- Decoding path requests only uses asymmetry of the Paley tournament. -/
theorem labels_ne_of_request {J : Finset (ℕ × ℕ)} {f : ℕ → Fin 7}
    (m : QMap J f) {a z b : ℕ} (az : (a,z) ∈ J) (zb : (z,b) ∈ J) :
    f a ≠ f b := by
  intro eq
  have h₁ := m (a, z) az
  have h₂ := m (z, b) zb
  change paley (f a) (f z) at h₁
  change paley (f z) (f b) at h₂
  exact paley_extension.1.1 _ _ h₁ (by simpa only [eq] using h₂)

end Seven
