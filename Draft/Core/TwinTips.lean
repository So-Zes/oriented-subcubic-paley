module

public import Draft.Parts.Arcs.Patch

@[expose] public section

/-!
# Two degree-two vertices with the same neighbours

A same-sense tip can be restored at once. At a tip with opposite signs, the
two common neighbours must receive distinct colours, which permits any two
prescribed signs at the other tip.
-/

namespace Seven.TwinTips

open Finset

variable {A : Finset (ℕ × ℕ)} {a b p q : ℕ}

private theorem only_two (o : Oriented A) (room : deg A a ≤ 2) (different : p ≠ q)
    (ap : Nb A a p) (aq : Nb A a q) {w : ℕ} (edge : Nb A a w) : w = p ∨ w = q := by
  rw [deg_eq_card_nbs o] at room
  by_contra! other
  exact (not_lt_of_ge room) (two_lt_card.2 ⟨w,mem_nbs.2 edge,p,mem_nbs.2 ap,q,mem_nbs.2 aq,
    other.1,other.2,different⟩)

private theorem put_back {f : ℕ → Fin 7} (o : Oriented A) (old : QMap (del A {a}) f)
    (room : deg A a ≤ 2) (different : p ≠ q) (ap : Nb A a p) (aq : Nb A a q)
    (c : Fin 7) (left : incident (dir A a p) c (f p)) (right : incident (dir A a q) c (f q)) :
    Maps A := by
  refine ⟨_,old.extend_last o.not_nb_self c fun w s hw => ?_⟩
  rw [hw.eq_dir o]
  rcases only_two o room different ap aq hw.nb with rfl | rfl
  · exact left
  · exact right

private theorem opposite_distinct {s t : Bool} {u x y : Fin 7} (opp : s ≠ t)
    (hx : incident s u x) (hy : incident t u y) : x ≠ y := by
  rintro rfl
  cases s <;> cases t <;> simp_all [paley_asymm]

/-- If each deletion of a twin tip maps, the entire graph maps. -/
theorem maps (o : Oriented A) (distinct : a ≠ b) (different : p ≠ q)
    (roomA : deg A a ≤ 2) (roomB : deg A b ≤ 2) (ap : Nb A a p) (aq : Nb A a q)
    (bp : Nb A b p) (bq : Nb A b q) (withoutA : Maps (del A {a})) (withoutB : Maps (del A {b})) :
    Maps A := by
  by_cases same : dir A a p = dir A a q
  · obtain ⟨f,hf⟩ := withoutA
    obtain ⟨c,hp,hq⟩ := exists_common' (dir A a p) (f p) (f q)
    exact put_back o hf roomA different ap aq c hp (same ▸ hq)
  · obtain ⟨f,hf⟩ := withoutB
    have aB : a ∉ ({b} : Finset ℕ) := by simpa using distinct
    have pB : p ∉ ({b} : Finset ℕ) := by simpa using (o.ne_of_nb bp).symm
    have qB : q ∉ ({b} : Finset ℕ) := by simpa using (o.ne_of_nb bq).symm
    have fpq := opposite_distinct same
      (hf.sarc (sarc_del.2 ⟨sarc_dir ap,aB,pB⟩)) (hf.sarc (sarc_del.2 ⟨sarc_dir aq,aB,qB⟩))
    obtain ⟨c,hp,hq⟩ := exists_between' fpq (dir A b p) (dir A b q)
    exact put_back o hf roomB different bp bq c hp hq

end Seven.TwinTips
