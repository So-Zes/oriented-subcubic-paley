module

public import Draft.Parts.Obst.Mixed

@[expose] public section

/-!
# The cubic graph with inequalities of the least graph

`MixMin R D`: R ∪ D is oriented, cubic on its support, has no nontrivial cut with fewer than three arcs; R and D
are disjoint; `Mix R D` fails, and holds after the deletion of one arc of R or one pair of D.

`Least.mixMin`: `MixMin (del A (twos A)) (pairs A)`, and the order drops by the number of pairs.
-/
namespace Seven.Obst
open Seven

structure MixMin (R D : Finset (ℕ × ℕ)) : Prop where
  ori : Oriented (R ∪ D)
  cubic : ∀ v ∈ supp (R ∪ D), deg (R ∪ D) v = 3
  three : ∀ X ⊆ supp (R ∪ D), X.Nonempty → X ≠ supp (R ∪ D) → 3 ≤ (cut (R ∪ D) X).card
  disj : Disjoint R D
  nomix : ¬ Mix R D
  minR : ∀ e ∈ R, Mix (R.erase e) D
  minD : ∀ e ∈ D, Mix R (D.erase e)

variable {A : Finset (ℕ × ℕ)}

theorem pairs_mem {d : ℕ × ℕ} (hd : d ∈ pairs A) :
    ∃ z ∈ twos A, d = ends A z := by
  obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hd; exact ⟨z, hz, rfl⟩

section
variable (L : Least A)
include L

theorem Least.supp_pairs : supp (pairs A) ⊆ supp A \ twos A := by
  intro v hv
  obtain ⟨w, n⟩ := mem_supp.1 hv
  have key : ∀ d ∈ pairs A, d.1 ∈ supp A \ twos A ∧ d.2 ∈ supp A \ twos A := by
    intro d hd
    obtain ⟨z, hz, rfl⟩ := pairs_mem hd
    have P := L.ends_spec (mem_twos.1 hz).2
    exact ⟨Finset.mem_sdiff.2 ⟨left_mem_supp P.2.1, (L.ends_not_two hz).1⟩,
      Finset.mem_sdiff.2 ⟨right_mem_supp P.2.2.1, (L.ends_not_two hz).2⟩⟩
  rcases n with n | n
  · exact (key _ n).1
  · exact (key _ n).2

theorem Least.supp_mixed : supp (del A (twos A) ∪ pairs A) ⊆ supp A \ twos A := by
  rw [supp_union]; exact Finset.union_subset supp_del L.supp_pairs

theorem Least.card_mixed :
    (supp (del A (twos A) ∪ pairs A)).card + (pairs A).card ≤ (supp A).card := by
  have := Finset.card_le_card L.supp_mixed
  have sub : twos A ⊆ supp A := Finset.filter_subset _ _
  rw [Finset.card_sdiff_of_subset sub] at this
  have := Finset.card_le_card sub
  rw [L.card_pairs]; omega

theorem Least.pair_not_R {d : ℕ × ℕ} (hd : d ∈ pairs A) :
    d ∉ del A (twos A) ∧ d.swap ∉ del A (twos A) := by
  obtain ⟨z, hz, rfl⟩ := pairs_mem hd
  have := L.ends_not_adj hz
  exact ⟨fun m => this (Or.inl (mem_del.1 m).1), fun m => this (Or.inr (mem_del.1 m).1)⟩

theorem Least.mixed_oriented : Oriented (del A (twos A) ∪ pairs A) := by
  rw [oriented_union]
  refine ⟨L.ori.del _, fun u v h k => ?_, fun u v h k => (L.pair_not_R k).2 (by simpa using h)⟩
  obtain ⟨z, hz, e⟩ := pairs_mem h
  obtain ⟨z', hz', e'⟩ := pairs_mem k
  have P := L.ends_spec (mem_twos.1 hz).2
  by_cases zz : z = z'
  · subst zz; rw [← e] at e'; simp only [Prod.mk.injEq] at e'
    rw [← e] at P; exact P.1 e'.1.symm
  · exact L.ends_ne hz hz' zz (Or.inr ⟨by rw [← e, ← e'], by rw [← e, ← e']⟩)

theorem Least.deg_pairs {v : ℕ} (_hv : v ∉ twos A) : deg (pairs A) v = (nbs A v ∩ twos A).card := by
  rw [deg_eq_sum, pairs, Finset.sum_image L.ends_injOn]
  rw [show nbs A v ∩ twos A = (twos A).filter (fun z => z ∈ nbs A v) by ext; simp [and_comm],
    Finset.card_filter]
  refine Finset.sum_congr rfl fun z hz => ?_
  have P := L.ends_spec (mem_twos.1 hz).2
  have hn : z ∈ nbs A v ↔ (ends A z).1 = v ∨ (ends A z).2 = v := by
    rw [mem_nbs, nb_comm, P.2.2.2.1]; constructor <;> rintro (h | h) <;> simp [h]
  by_cases a : (ends A z).1 = v <;> by_cases b : (ends A z).2 = v
  · exact absurd (a.trans b.symm) P.1
  all_goals simp [a, b, hn]

theorem Least.mixed_cubic : ∀ v ∈ supp (del A (twos A) ∪ pairs A), deg (del A (twos A) ∪ pairs A) v = 3 := by
  intro v hv
  have m := Finset.mem_sdiff.1 (L.supp_mixed hv)
  have d3 : deg A v = 3 := by
    rcases L.deg_two_le m.1 with h | h
    · exact absurd (mem_twos.2 ⟨m.1, h⟩) m.2
    · exact h
  have dis : Disjoint (del A (twos A)) (pairs A) := by
    rw [Finset.disjoint_right]; intro d hd; exact (L.pair_not_R hd).1
  rw [deg_union dis, L.deg_pairs m.2, deg_del L.ori m.2, d3]

end
end Seven.Obst
