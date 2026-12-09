module

public import Draft.Core.Induction

@[expose] public section

/-!
# One inequality on a proper shore

Section 5.1(a) needs an inequality even when the underlying graph contains a
square. A fresh directed two-edge path enforces it. Paying for its two new
incidences uses the four-cut bound only on sets containing both ports.
-/

namespace Seven

variable {A : Finset (ℕ × ℕ)} {X Y : Finset ℕ}

/-- The cut of an old set pays two incidences for each of its requested ports. -/
theorem C4C.inequality_cut (h : C4C A) (sub : Y ⊆ supp A)
    (room : Y.card + 2 ≤ (supp A).card) {p q : ℕ} (ne : p ≠ q) :
    2 * ((if p ∈ Y then 1 else 0) + (if q ∈ Y then 1 else 0)) ≤
      (cut A Y).card := by
  have proper : Y ⊂ supp A := Finset.ssubset_iff_subset_ne.2 ⟨sub, by
    rintro eq
    rw [eq] at room
    omega⟩
  by_cases hp : p ∈ Y <;> by_cases hq : q ∈ Y
  · have two := Finset.one_lt_card.2 ⟨p, hp, q, hq, ne⟩
    simpa [hp, hq] using h.four Y sub two room
  · have bound := h.three _ proper ⟨p, hp⟩
    simp [hp, hq]
    omega
  · have bound := h.three _ proper ⟨q, hq⟩
    simp [hp, hq]
    omega
  · simp [hp, hq]

/-- Internal count when the two fresh arcs are inserted into the exterior. -/
theorem inside_inequality (B : Finset (ℕ × ℕ)) {p q z : ℕ} (pz : p ≠ z)
    (fresh : z ∉ supp B) (S : Finset ℕ) :
    (inside (insert (p, z) (insert (z, q) B)) S).card =
      (inside B S).card + (if p ∈ S ∧ z ∈ S then 1 else 0) +
      (if z ∈ S ∧ q ∈ S then 1 else 0) := by
  have hzq : (z, q) ∉ B := fun he => fresh (left_mem_supp he)
  have hpz : (p, z) ∉ insert (z, q) B := by
    intro he
    rcases Finset.mem_insert.1 he with eq | he
    · exact pz (congrArg Prod.fst eq)
    · exact fresh (right_mem_supp he)
  rw [card_inside, Finset.sum_insert hpz, Finset.sum_insert hzq, ← card_inside]
  change (if p ∈ S ∧ z ∈ S then 1 else 0) +
      ((if z ∈ S ∧ q ∈ S then 1 else 0) + (inside B S).card) = _
  ac_rfl

/-- Erasing the fresh centre from a test set recovers the old internal arcs. -/
theorem inside_inequality_base {S : Finset ℕ} {z : ℕ} (fresh : z ∉ supp A)
    (old : S.erase z ⊆ supp A \ X) :
    inside (del A X) S = inside A (S.erase z) := by
  ext e
  simp only [mem_inside, mem_del]
  constructor
  · rintro ⟨⟨he, _, _⟩, ht, hh⟩
    exact ⟨he, Finset.mem_erase.2 ⟨fun eq => fresh (eq ▸ fst_mem_supp he), ht⟩,
      Finset.mem_erase.2 ⟨fun eq => fresh (eq ▸ snd_mem_supp he), hh⟩⟩
  · rintro ⟨he, ht, hh⟩
    exact ⟨⟨he, (Finset.mem_sdiff.1 (old ht)).2, (Finset.mem_sdiff.1 (old hh)).2⟩,
      (Finset.mem_erase.1 ht).2, (Finset.mem_erase.1 hh).2⟩

/-- Lemma 5.1(a), first assertion. Deleting any two or more vertices suffices.
The two ports may have become isolated after deletion. -/
theorem C4C.one_inequality_surgery (h : C4C A) (hX : X ⊆ supp A) (large : 2 ≤ X.card)
    {p q : ℕ} (hp : OuterAt A X p) (hq : OuterAt A X q) (ne : p ≠ q) :
    ∃ J : Finset (ℕ × ℕ), Subcubic J ∧
      (∀ S ⊆ supp J, S.Nonempty → 2 * (inside J S).card + 3 ≤ 3 * S.card) ∧
      (Maps J → ∃ f, QMap (del A X) f ∧ f p ≠ f q) := by
  obtain ⟨z, fresh⟩ := exists_fresh (supp A)
  let B := del A X
  let J := insert (p, z) (insert (z, q) B)
  have hb : z ∉ supp B := fun hz => fresh (supp_mono del_subset hz)
  have pz : p ≠ z := fun eq => fresh (eq ▸ (Finset.mem_sdiff.1 hp.mem_exterior).1)
  have qz : q ≠ z := fun eq => fresh (eq ▸ (Finset.mem_sdiff.1 hq.mem_exterior).1)
  have d : Subcubic A := subcubic_of_supp fun v hv => (h.cubic v hv).le
  have dz : deg B z = 0 := deg_eq_zero.2 hb
  have dc₁ := subcubic_insert_ports (d.del X) qz.symm (by omega : deg B z ≤ 2) (hq.capacity h.oriented d)
  have dp : deg (insert (z, q) B) p ≤ 2 := by
    have k := deg_insert_le B z q p
    have base : deg B p ≤ 2 := hp.capacity h.oriented d
    simpa [pz.symm, ne.symm] using k.trans (by simpa [pz.symm, ne.symm] using base)
  have dz' : deg (insert (z, q) B) z ≤ 2 := by
    have k := deg_insert_le B z q z
    simpa [qz, dz] using k.trans (by simp [qz, dz] : _ ≤ 2)
  have dj : Subcubic J := subcubic_insert_ports dc₁ pz dp dz'
  have support : supp J ⊆ insert z (supp A \ X) := by
    intro v hv
    change v ∈ supp (insert (p, z) (insert (z, q) B)) at hv
    simp only [supp_insert, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with (rfl | rfl) | (rfl | rfl) | old
    · exact Finset.mem_insert_of_mem hp.mem_exterior
    · exact Finset.mem_insert_self ..
    · exact Finset.mem_insert_self ..
    · exact Finset.mem_insert_of_mem hq.mem_exterior
    · exact Finset.mem_insert_of_mem (supp_del old)
  have sparse (S : Finset ℕ) (hS : S ⊆ supp J) (nonempty : S.Nonempty) :
      2 * (inside J S).card + 3 ≤ 3 * S.card := by
    let Y := S.erase z
    have old : Y ⊆ supp A \ X := by
      intro v hv
      obtain ⟨notz, inS⟩ := Finset.mem_erase.1 hv
      exact (Finset.mem_insert.1 (support (hS inS))).resolve_left notz
    have sub : Y ⊆ supp A := old.trans Finset.sdiff_subset
    have room : Y.card + 2 ≤ (supp A).card := by
      have := Finset.card_le_card old
      have := Finset.card_sdiff_add_card_eq_card hX
      omega
    have original := cubic_cut (A := A) (X := Y) fun v hv => h.cubic v (sub hv)
    have added := inside_inequality B (q := q) pz hb S
    change (inside J S).card = (inside (del A X) S).card + _ + _ at added
    rw [inside_inequality_base fresh old] at added
    change (inside J S).card = (inside A Y).card + _ + _ at added
    by_cases hz : z ∈ S
    · have sc : Y.card + 1 = S.card := Finset.card_erase_add_one hz
      have pay := h.inequality_cut sub room ne
      have pp : p ∈ Y ↔ p ∈ S := by simp [Y, pz]
      have pq : q ∈ Y ↔ q ∈ S := by simp [Y, qz]
      simp only [pp, pq] at pay
      by_cases ps : p ∈ S <;> by_cases qs : q ∈ S <;>
        simp [hz, ps, qs] at added pay <;> omega
    · have eq : Y = S := Finset.erase_eq_of_notMem hz
      have proper : Y ⊂ supp A := Finset.ssubset_iff_subset_ne.2 ⟨sub, by
        rintro heq
        rw [heq] at room
        omega⟩
      have lower := h.three _ proper (eq ▸ nonempty)
      have sc := congrArg Finset.card eq
      simp [hz] at added
      omega
  refine ⟨J, dj, sparse, ?_⟩
  rintro ⟨f, hf⟩
  refine ⟨f, fun e he => hf e (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem he)), ?_⟩
  intro eq
  have l := hf (p, z) (Finset.mem_insert_self ..)
  have r := hf (z, q) (Finset.mem_insert_of_mem (Finset.mem_insert_self ..))
  change paley (f p) (f z) at l
  change paley (f z) (f q) at r
  rw [eq] at l
  exact paley_extension.1.1 _ _ l r

end Seven
