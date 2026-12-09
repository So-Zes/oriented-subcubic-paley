module

public import Draft.Core.PinPullback

@[expose] public section

/-!
# The order and degrees of a pinned graph

Each active pin preserves every old degree and adds a single degree-two
vertex. This also applies when a new pin acts on an arc introduced by an
earlier operation.
-/

namespace Seven.ArcPin

open Finset

private theorem distinct_legs (p : ArcPin) :
    leg p.left p.middle p.fromLeft ≠ leg p.right p.middle p.fromRight := by
  cases p with
  | mk a b z s t ab =>
    cases s <;> cases t <;> simp [leg] <;> grind

private theorem degree_leg (v a z : ℕ) (s : Bool) :
    deg {leg a z s} v = (if a = v then 1 else 0) + (if z = v then 1 else 0) := by
  cases s <;> simp [leg, Nat.add_comm]

private theorem degree_arcs (p : ArcPin) (v : ℕ) :
    deg p.arcs v = (if p.left = v then 1 else 0) + (if p.right = v then 1 else 0) +
      2 * (if p.middle = v then 1 else 0) := by
  let a := leg p.left p.middle p.fromLeft
  let b := leg p.right p.middle p.fromRight
  have dis : Disjoint ({a} : ArcSet) {b} := by simpa using distinct_legs p
  change deg (insert a {b}) v = _
  rw [← singleton_union, deg_union dis]
  change deg {leg p.left p.middle p.fromLeft} v + deg {leg p.right p.middle p.fromRight} v = _
  rw [degree_leg, degree_leg]
  omega

private theorem separated {p : ArcPin} {A : ArcSet} (fresh : p.middle ∉ supp A) :
    Disjoint (A.erase p.old) p.arcs := by
  apply disjoint_left.2
  intro e old new
  rcases touches new with eq | eq
  · exact fresh (eq ▸ fst_mem_supp (mem_of_mem_erase old))
  · exact fresh (eq ▸ snd_mem_supp (mem_of_mem_erase old))

/-- The degree of every vertex after an active pin. -/
theorem degree_expand (p : ArcPin) {A : ArcSet} (used : p.old ∈ A) (fresh : p.middle ∉ supp A)
    (v : ℕ) : deg (p.expand A) v = if p.middle = v then 2 else deg A v := by
  have cut : deg A v = (if p.left = v then 1 else 0) + (if p.right = v then 1 else 0) +
      deg (A.erase p.old) v := by
    conv_lhs => rw [← insert_erase used]
    exact deg_insert (notMem_erase _ _) v
  rw [expand, ite_eq_left used, deg_union (separated fresh), degree_arcs]
  by_cases hz : p.middle = v
  · subst v
    have zero := deg_eq_zero.2 fresh
    simp
    omega
  · simp [hz]
    omega

private theorem oriented_legs (p : ArcPin) (az : p.left ≠ p.middle) (bz : p.right ≠ p.middle) :
    Oriented p.arcs := by
  cases p with
  | mk a b z s t ab =>
    change a ≠ z at az
    change b ≠ z at bz
    cases s <;> cases t <;> simp [Oriented, arcs, leg] <;> grind

theorem oriented_expand (p : ArcPin) {A : ArcSet} (fresh : p.middle ∉ supp A) (o : Oriented A) :
    Oriented (p.expand A) := by
  by_cases h : p.old ∈ A
  · have az : p.left ≠ p.middle := fun eq => fresh (eq ▸ fst_mem_supp h)
    have bz : p.right ≠ p.middle := fun eq => fresh (eq ▸ snd_mem_supp h)
    rw [expand, ite_eq_left h, oriented_union]
    refine ⟨o.mono (erase_subset _ _), oriented_legs p az bz, ?_⟩
    intro u v old rev
    rcases touches rev with eq | eq
    · exact fresh (eq ▸ right_mem_supp (mem_of_mem_erase old))
    · exact fresh (eq ▸ left_mem_supp (mem_of_mem_erase old))
  · simpa [expand, h] using o

theorem subcubic_expand (p : ArcPin) {A : ArcSet} (fresh : p.middle ∉ supp A) (d : Subcubic A) :
    Subcubic (p.expand A) := by
  by_cases h : p.old ∈ A
  · intro v
    rw [p.degree_expand h fresh]
    split
    · decide
    · exact d v
  · simpa [expand, h] using d

theorem support_expand (p : ArcPin) {A : ArcSet} (used : p.old ∈ A) (fresh : p.middle ∉ supp A) :
    supp (p.expand A) = insert p.middle (supp A) := by
  ext v
  rw [← deg_pos, mem_insert, ← deg_pos, p.degree_expand used fresh]
  by_cases eq : p.middle = v
  · subst v
    simp
  · simp [eq, Ne.symm eq]

theorem order_expand (p : ArcPin) {A : ArcSet} (fresh : p.middle ∉ supp A) :
    (supp (p.expand A)).card ≤ (supp A).card + 1 := by
  by_cases h : p.old ∈ A
  · rw [p.support_expand h fresh, card_insert_of_notMem fresh]
  · simp [expand, h]

/-- All pinned graphs have the hypotheses of Theorem S whenever the
number of available vertex slots exceeds the number of chosen pins. -/
theorem legal_all (ps : List ArcPin) {A : ArcSet} (fresh : Fresh ps A)
    (o : Oriented A) (d : Subcubic A) : Oriented (expandAll ps A) ∧ Subcubic (expandAll ps A) ∧
      (supp (expandAll ps A)).card ≤ (supp A).card + ps.length := by
  induction ps generalizing A with
  | nil => exact ⟨o, d, le_rfl⟩
  | cons p ps ih =>
    obtain ⟨on, dn, count⟩ :=
      ih fresh.2 (p.oriented_expand fresh.1 o) (p.subcubic_expand fresh.1 d)
    refine ⟨on, dn, ?_⟩
    change (supp (expandAll ps (p.expand A))).card ≤ (supp A).card + (ps.length + 1)
    have := p.order_expand fresh.1
    omega

end Seven.ArcPin
