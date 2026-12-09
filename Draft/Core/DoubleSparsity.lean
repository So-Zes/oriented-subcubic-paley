module

public import Draft.Core.DoubleBudget

@[expose] public section

/-!
# Deficits of the four-pole with two inequality paths

The old exterior has four missing incidences. Adding two two-edge paths
leaves a deficit of two on the whole vertex set. Every nonempty proper set
has deficit at least three.
-/

namespace Seven

/-- Four exterior vertices, paired as 01 and 23, with fresh middle vertices. -/
structure DoublePatch (G : Finset (ℕ × ℕ)) (X : Finset ℕ) where
  ends : Fin 4 ↪ ℕ
  outer : ∀ i, OuterAt G X (ends i)
  z : ℕ
  w : ℕ
  fresh_z : z ∉ supp G
  fresh_w : w ∉ supp G
  zw : z ≠ w

namespace DoublePatch

variable {G : Finset (ℕ × ℕ)} {X : Finset ℕ} (P : DoublePatch G X)

def first : Finset (ℕ × ℕ) :=
  insert (P.ends 0, P.z) (insert (P.z, P.ends 1) (del G X))

def graph : Finset (ℕ × ℕ) :=
  insert (P.ends 2, P.w) (insert (P.w, P.ends 3) P.first)

def sites : Finset ℕ := insert P.z (insert P.w (supp G \ X))

def old (S : Finset ℕ) : Finset ℕ := (S.erase P.w).erase P.z

theorem end_ne_z (i : Fin 4) : P.ends i ≠ P.z :=
  fun eq => P.fresh_z (eq ▸ (Finset.mem_sdiff.1 (P.outer i).mem_exterior).1)

theorem end_ne_w (i : Fin 4) : P.ends i ≠ P.w :=
  fun eq => P.fresh_w (eq ▸ (Finset.mem_sdiff.1 (P.outer i).mem_exterior).1)

theorem w_not_first : P.w ∉ supp P.first := by
  intro hw
  simp only [first, supp_insert, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with (h | h) | (h | h) | h
  · exact P.end_ne_w 0 h.symm
  · exact P.zw h.symm
  · exact P.zw h.symm
  · exact P.end_ne_w 1 h.symm
  · exact P.fresh_w (supp_mono del_subset h)

theorem old_subset {S : Finset ℕ} (hS : S ⊆ P.sites) : P.old S ⊆ supp G \ X := by
  intro v hv
  obtain ⟨nz, hw⟩ := Finset.mem_erase.1 hv
  obtain ⟨nw, hs⟩ := Finset.mem_erase.1 hw
  exact (Finset.mem_insert.1 ((Finset.mem_insert.1 (hS hs)).resolve_left nz)).resolve_left nw

theorem end_mem_old (S : Finset ℕ) (i : Fin 4) : P.ends i ∈ P.old S ↔ P.ends i ∈ S := by
  simp [old, P.end_ne_z i, P.end_ne_w i]

private theorem inside_erase_fresh {A : Finset (ℕ × ℕ)} {u : ℕ} (fresh : u ∉ supp A)
    (S : Finset ℕ) : inside A S = inside A (S.erase u) := by
  ext e
  simp only [mem_inside, Finset.mem_erase]
  constructor
  · rintro ⟨he, ha, hb⟩
    exact ⟨he, ⟨fun eq => fresh (eq ▸ fst_mem_supp he), ha⟩,
      ⟨fun eq => fresh (eq ▸ snd_mem_supp he), hb⟩⟩
  · exact fun h => ⟨h.1, h.2.1.2, h.2.2.2⟩

theorem inside_count {S : Finset ℕ} (hS : S ⊆ P.sites) :
    (inside P.graph S).card = (inside G (P.old S)).card +
      (if P.z ∈ S then portCount (P.old S) (P.ends 0) (P.ends 1) else 0) +
      (if P.w ∈ S then portCount (P.old S) (P.ends 2) (P.ends 3) else 0) := by
  have zfresh : P.z ∉ supp (del G X) := fun k => P.fresh_z (supp_mono del_subset k)
  have wfresh : P.w ∉ supp (del G X) := fun k => P.fresh_w (supp_mono del_subset k)
  have one := inside_inequality (del G X) (q := P.ends 1) (P.end_ne_z 0) zfresh S
  have two := inside_inequality P.first (q := P.ends 3) (P.end_ne_w 2) P.w_not_first S
  change (inside P.first S).card = _ at one
  change (inside P.graph S).card = _ at two
  rw [inside_erase_fresh wfresh S, inside_inequality_base P.fresh_z (P.old_subset hS)] at one
  rw [two, one]
  simp only [portCount, P.end_mem_old]
  by_cases hz : P.z ∈ S <;> by_cases hw : P.w ∈ S <;> simp [hz, hw, old, Nat.add_assoc]

private theorem erase_count (S : Finset ℕ) (u : ℕ) :
    (S.erase u).card + (if u ∈ S then 1 else 0) = S.card := by
  by_cases hu : u ∈ S
  · simpa [hu] using Finset.card_erase_add_one hu
  · simp [hu]

theorem site_count (S : Finset ℕ) :
    (P.old S).card + (if P.z ∈ S then 1 else 0) + (if P.w ∈ S then 1 else 0) = S.card := by
  have a := erase_count (S.erase P.w) P.z
  have hz : P.z ∈ S.erase P.w ↔ P.z ∈ S := by simp [P.zw]
  simp only [hz] at a
  rw [old, a, erase_count]

theorem old_sites : P.old P.sites = supp G \ X := by
  refine Finset.Subset.antisymm (P.old_subset (Finset.Subset.refl _)) fun v hv => ?_
  have vg := (Finset.mem_sdiff.1 hv).1
  exact Finset.mem_erase.2 ⟨fun eq => P.fresh_z (eq ▸ vg), Finset.mem_erase.2
    ⟨fun eq => P.fresh_w (eq ▸ vg), Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hv)⟩⟩

theorem full_count : P.sites.card = (supp G \ X).card + 2 := by
  have hc := P.site_count P.sites
  rw [P.old_sites] at hc
  simpa [sites, Nat.add_assoc] using hc.symm

theorem full_deficit (h : C4C G) (four : (cut G X).card = 4) :
    2 * (inside P.graph P.sites).card + 2 = 3 * P.sites.card := by
  have cnt := P.inside_count (S := P.sites) (Finset.Subset.refl _)
  rw [P.old_sites] at cnt
  have hz : P.z ∈ P.sites := Finset.mem_insert_self ..
  have hw : P.w ∈ P.sites := Finset.mem_insert_of_mem (Finset.mem_insert_self ..)
  have he (i : Fin 4) := (P.outer i).mem_exterior
  simp [hz, hw, portCount, he] at cnt
  have old := cubic_cut (A := G) (X := supp G \ X) fun v hv => h.cubic v (Finset.mem_sdiff.1 hv).1
  rw [cut_compl, four] at old
  have sc := P.full_count
  omega

theorem strict_sparse (h : C4C G) (sub : X ⊆ supp G) (large : 2 ≤ X.card)
    (four : (cut G X).card = 4)
    (ports : outerPorts G X ⊆ {P.ends 0, P.ends 1, P.ends 2, P.ends 3})
    {S : Finset ℕ} (proper : S ⊂ P.sites) (nonempty : S.Nonempty) :
    2 * (inside P.graph S).card + 3 ≤ 3 * S.card := by
  have subS := (Finset.ssubset_iff_subset_ne.1 proper).1
  have sc := P.site_count S
  have sn := Finset.card_pos.2 nonempty
  have active : (P.old S).Nonempty ∨ decide (P.z ∈ S) = true ∨ decide (P.w ∈ S) = true := by
    by_cases hz : P.z ∈ S
    · exact Or.inr (Or.inl (decide_eq_true hz))
    · by_cases hw : P.w ∈ S
      · exact Or.inr (Or.inr (decide_eq_true hw))
      · simp [hz, hw] at sc
        exact Or.inl (Finset.card_pos.1 (by omega))
  have strict : decide (P.z ∈ S) = true → decide (P.w ∈ S) = true → P.old S ≠ supp G \ X := by
    intro l r eq
    have a := Finset.card_lt_card proper
    rw [P.full_count] at a
    simp [of_decide_eq_true l, of_decide_eq_true r, eq] at sc
    omega
  have cost := h.two_path_budget sub large four (P.old_subset subS)
    (P.ends 0) (P.ends 1) (P.ends 2) (P.ends 3) (P.ends.injective.ne (by decide +kernel))
    (P.ends.injective.ne (by decide +kernel)) ports _ _ active strict
  have cnt := P.inside_count subS
  have old := cubic_cut (A := G) (X := P.old S)
    fun v hv => h.cubic v (Finset.mem_sdiff.1 (P.old_subset subS hv)).1
  by_cases hz : P.z ∈ S <;> by_cases hw : P.w ∈ S <;>
    simp [hz, hw] at cost sc cnt <;> omega

end DoublePatch
end Seven
