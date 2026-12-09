module

public import Draft.Core.FourPole
public import Draft.Core.SingleInequality

@[expose] public section

/-!
# The sparsity count for two inequality paths

A proper subset of the exterior that contains all four ports has at least
seven cut edges in the original graph. This accounts for the only case in
which both new path vertices cost more than the original four-cut bound.
-/

namespace Seven

variable {G : Finset (ℕ × ℕ)} {X Y : Finset ℕ}

theorem cut_subset_of_outerPorts (old : Y ⊆ supp G \ X) (ports : outerPorts G X ⊆ Y) :
    cut G X ⊆ cut G Y := by
  rintro ⟨a,b⟩ he
  obtain ⟨edge, diff⟩ := mem_cut.1 he
  refine mem_cut.2 ⟨edge, ?_⟩
  change ¬ (a ∈ X ↔ b ∈ X) at diff
  change ¬ (a ∈ Y ↔ b ∈ Y)
  by_cases aX : a ∈ X
  · have bX : b ∉ X := fun hb => diff ⟨fun _ => hb, fun _ => aX⟩
    have bY := ports (mem_outerPorts.2 ⟨bX, a, aX, Or.inr edge⟩)
    exact fun eq => (Finset.mem_sdiff.1 (old (eq.2 bY))).2 aX
  · have bX : b ∈ X := Classical.byContradiction fun hn =>
      diff ⟨fun hx => (aX hx).elim, fun hx => (hn hx).elim⟩
    have aY := ports (mem_outerPorts.2 ⟨aX, b, bX, Or.inl edge⟩)
    exact fun eq => (Finset.mem_sdiff.1 (old (eq.1 aY))).2 bX

theorem C4C.all_four_ports_cut (h : C4C G) (sub : X ⊆ supp G) (hn : X.Nonempty)
    (four : (cut G X).card = 4) (old : Y ⊂ supp G \ X) (ports : outerPorts G X ⊆ Y) :
    7 ≤ (cut G Y).card := by
  have inc := (Finset.ssubset_iff_subset_ne.1 old).1
  have dis : Disjoint X Y :=
    Finset.disjoint_left.2 fun _ hx hy => (Finset.mem_sdiff.1 (inc hy)).2 hx
  obtain ⟨u, ub, uy⟩ := Finset.exists_of_ssubset old
  have both : X ∪ Y ⊆ supp G := Finset.union_subset sub (inc.trans Finset.sdiff_subset)
  have proper : X ∪ Y ⊂ supp G := (Finset.ssubset_iff_of_subset both).2
    ⟨u, (Finset.mem_sdiff.1 ub).1, fun hu => (Finset.mem_union.1 hu).elim (Finset.mem_sdiff.1 ub).2 uy⟩
  have lower := h.three _ proper (hn.mono Finset.subset_union_left)
  have balance := card_cut_union_disjoint G dis
  rw [Finset.inter_eq_left.2 (cut_subset_of_outerPorts inc ports), four] at balance
  omega

/-- The count of ends of one request that lie on the old test shore. -/
def portCount (Y : Finset ℕ) (p q : ℕ) : ℕ :=
  (if p ∈ Y then 1 else 0) + (if q ∈ Y then 1 else 0)

private theorem portCount_le (p q : ℕ) (Y : Finset ℕ) : portCount Y p q ≤ 2 := by
  unfold portCount
  split_ifs <;> decide +kernel

private theorem both_mem_of_portCount {p q : ℕ} (k : 2 ≤ portCount Y p q) : p ∈ Y ∧ q ∈ Y := by
  by_cases hp : p ∈ Y <;> by_cases hq : q ∈ Y <;> simp_all [portCount]

/-- The cost of the arcs internal to a proper test set is paid by its old cut
and by three units for each included path centre. The two flags specify which
centres belong to the test set; disjointness is needed only at each pair. -/
theorem C4C.two_path_budget (h : C4C G) (sub : X ⊆ supp G) (large : 2 ≤ X.card)
    (four : (cut G X).card = 4) (old : Y ⊆ supp G \ X)
    (p q r s : ℕ) (pq : p ≠ q) (rs : r ≠ s)
    (ports : outerPorts G X ⊆ {p, q, r, s}) (left right : Bool)
    (active : Y.Nonempty ∨ left = true ∨ right = true)
    (strict : left = true → right = true → Y ≠ supp G \ X) :
    2 * ((if left then portCount Y p q else 0) + (if right then portCount Y r s else 0)) + 3 ≤
      (cut G Y).card + 3 * ((if left then 1 else 0) + (if right then 1 else 0)) := by
  have ysub : Y ⊆ supp G := old.trans Finset.sdiff_subset
  have room : Y.card + 2 ≤ (supp G).card := by
    have := Finset.card_le_card old
    have := Finset.card_sdiff_add_card_eq_card sub
    omega
  have cut_three (yn : Y.Nonempty) : 3 ≤ (cut G Y).card := by
    apply h.three _ _ yn
    refine Finset.ssubset_iff_subset_ne.2 ⟨ysub, fun eq => ?_⟩
    rw [eq] at room
    omega
  cases left <;> cases right
  · simpa using cut_three (by simpa using active)
  · have paid := h.inequality_cut ysub room rs
    simpa [portCount] using Nat.add_le_add_right paid 3
  · have paid := h.inequality_cut ysub room pq
    simpa [portCount] using Nat.add_le_add_right paid 3
  · change 2 * (portCount Y p q + portCount Y r s) + 3 ≤ (cut G Y).card + 6
    by_cases yn : Y.Nonempty
    · have k := cut_three yn
      have u := portCount_le p q Y
      have v := portCount_le r s Y
      by_cases inexpensive : portCount Y p q + portCount Y r s ≤ 3
      · omega
      · obtain ⟨yp, yq⟩ := both_mem_of_portCount (by omega : 2 ≤ portCount Y p q)
        obtain ⟨yr, ys⟩ := both_mem_of_portCount (by omega : 2 ≤ portCount Y r s)
        have hits : outerPorts G X ⊆ Y := ports.trans (by
          simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
          exact ⟨yp, yq, yr, ys⟩)
        have stronger := h.all_four_ports_cut sub (Finset.card_pos.1 (by omega)) four
          (Finset.ssubset_iff_subset_ne.2 ⟨old, strict rfl rfl⟩) hits
        omega
    · have empty := Finset.not_nonempty_iff_eq_empty.1 yn
      simp [empty, portCount]

end Seven
