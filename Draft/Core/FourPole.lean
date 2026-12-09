module

public import Draft.Parts.Arcs.Calc

@[expose] public section

/-!
# Cut geometry of a four-pole

This is the boundary count in §5.1. The cut of two disjoint shores counts each arc
between them twice before gluing. On either side of a four-cut with at least three
vertices, its four ends are distinct.
-/

namespace Seven

variable {V : Type*} [DecidableEq V] {A : Finset (V × V)} {X W : Finset V}

/-- Neighbours in the exterior that meet the shore. -/
def outerPorts (A : Finset (V × V)) (X : Finset V) : Finset V :=
  (supp A \ X).filter fun v => (nbs A v ∩ X).Nonempty

theorem mem_outerPorts {v : V} :
    v ∈ outerPorts A X ↔ v ∉ X ∧ ∃ x ∈ X, Nb A v x := by
  constructor
  · intro hv
    obtain ⟨hb, x, hx⟩ := Finset.mem_filter.1 hv
    obtain ⟨hn, hX⟩ := Finset.mem_inter.1 hx
    exact ⟨(Finset.mem_sdiff.1 hb).2, x, hX, mem_nbs.1 hn⟩
  · rintro ⟨hout, x, hx, hn⟩
    exact Finset.mem_filter.2 ⟨Finset.mem_sdiff.2 ⟨hn.left_mem, hout⟩,
      x, Finset.mem_inter.2 ⟨mem_nbs.2 hn, hx⟩⟩

/-- Moving an exterior vertex across a four-cut would violate cyclic connectivity
if that vertex had two neighbours on the shore. -/
theorem C4C.fourPole_degree (h : C4C A) (hX : X ⊆ supp A) (large : 2 ≤ X.card)
    (room : X.card + 3 ≤ (supp A).card) (four : (cut A X).card = 4)
    {v : V} (hv : v ∈ supp A \ X) : (nbs A v ∩ X).card ≤ 1 := by
  obtain ⟨hvA, hvX⟩ := Finset.mem_sdiff.1 hv
  have size := Finset.card_insert_of_notMem hvX
  have bound := h.four (insert v X) (Finset.insert_subset hvA hX) (by omega) (by omega)
  have balance := cut_insert h.oriented hvX
  rw [h.cubic v hvA, four] at balance
  omega

theorem C4C.fourPole_unique (h : C4C A) (hX : X ⊆ supp A) (large : 2 ≤ X.card)
    (room : X.card + 3 ≤ (supp A).card) (four : (cut A X).card = 4)
    {v a b : V} (hv : v ∉ X) (ha : a ∈ X) (hb : b ∈ X)
    (hva : Nb A v a) (hvb : Nb A v b) : a = b :=
  Finset.card_le_one_iff.1
    (h.fourPole_degree hX large room four (Finset.mem_sdiff.2 ⟨hva.left_mem, hv⟩))
    (Finset.mem_inter.2 ⟨mem_nbs.2 hva, ha⟩) (Finset.mem_inter.2 ⟨mem_nbs.2 hvb, hb⟩)

/-- Count boundary edges from the other side, including the case when an
exterior vertex has several neighbours on the shore. -/
theorem card_cut_from_outside (o : Oriented A) (X : Finset V) :
    (cut A X).card = ∑ v ∈ supp A \ X, (nbs A v ∩ X).card := by
  rw [← cut_compl, card_cut_eq_sum o]
  refine Finset.sum_congr rfl fun v _ => congrArg Finset.card ?_
  ext w
  simp only [Finset.mem_sdiff, Finset.mem_inter, mem_nbs]
  exact ⟨fun p => ⟨p.1, Classical.byContradiction fun hw => p.2 ⟨p.1.right_mem, hw⟩⟩,
    fun p => ⟨p.1, fun hw => hw.2 p.2⟩⟩

theorem C4C.fourPole_ports (h : C4C A) (hX : X ⊆ supp A) (large : 2 ≤ X.card)
    (room : X.card + 3 ≤ (supp A).card) (four : (cut A X).card = 4) :
    (outerPorts A X).card = 4 := by
  rw [← four, card_cut_from_outside h.oriented, outerPorts, Finset.card_filter]
  refine Finset.sum_congr rfl fun v hv => ?_
  have limit := h.fourPole_degree hX large room four hv
  by_cases hn : (nbs A v ∩ X).Nonempty
  · rw [ite_eq_left hn]
    have := Finset.card_pos.2 hn
    omega
  · rw [ite_eq_right hn]
    have := mt Finset.card_pos.1 hn
    omega

theorem C4C.fourPole_both_ports (h : C4C A) (hX : X ⊆ supp A) (large : 3 ≤ X.card)
    (room : X.card + 3 ≤ (supp A).card) (four : (cut A X).card = 4) :
    (outerPorts A X).card = 4 ∧ (outerPorts A (supp A \ X)).card = 4 := by
  have size := Finset.card_sdiff_add_card_eq_card hX
  exact ⟨h.fourPole_ports hX (by omega) room four,
    h.fourPole_ports Finset.sdiff_subset (by omega) (by omega) (by rwa [cut_compl])⟩

/-- The common elements of the two cuts are precisely the arcs between the
disjoint shores. These arcs disappear from the cut of their union. -/
theorem card_cut_union_disjoint (A : Finset (V × V)) (dis : Disjoint X W) :
    (cut A (X ∪ W)).card + 2 * (cut A X ∩ cut A W).card =
      (cut A X).card + (cut A W).card := by
  classical
  have common : cut A X ∩ cut A W = A.filter (fun e =>
      ¬ (e.1 ∈ X ↔ e.2 ∈ X) ∧ ¬ (e.1 ∈ W ↔ e.2 ∈ W)) := by
    ext e
    simp only [Finset.mem_inter, mem_cut, Finset.mem_filter]
    tauto
  rw [common, Finset.card_filter]
  simp only [card_cut, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  have ha : e.1 ∈ X → e.1 ∉ W := fun hx => Finset.disjoint_left.1 dis hx
  have hb : e.2 ∈ X → e.2 ∉ W := fun hx => Finset.disjoint_left.1 dis hx
  by_cases a : e.1 ∈ X <;> by_cases b : e.2 ∈ X <;>
    by_cases c : e.1 ∈ W <;> by_cases d : e.2 ∈ W <;> simp_all

/-- The two inequalities in the proof of Lemma 5.1. Here `u` counts occupied
boundary places and `t` bounds the remaining boundary edges. -/
theorem C4C.fourPole_budget (h : C4C A) (hX : X ⊆ supp A) (large : 2 ≤ X.card)
    (four : (cut A X).card = 4) (hW : W ⊆ supp A \ X) (pair : 2 ≤ W.card)
    {t u : ℕ} (used : u ≤ (cut A X ∩ cut A W).card) (budget : (cut A W).card ≤ t + u) :
    4 ≤ t + u ∧ (cut A (X ∪ W)).card + u ≤ 4 + t := by
  have dis : Disjoint X W :=
    Finset.disjoint_left.2 fun _ hx hw => (Finset.mem_sdiff.1 (hW hw)).2 hx
  have hw_supp : W ⊆ supp A := fun v hv => (Finset.mem_sdiff.1 (hW hv)).1
  have total := Finset.card_le_card (Finset.union_subset hX hw_supp)
  rw [Finset.card_union_of_disjoint dis] at total
  have lower := h.four W hw_supp pair (by omega)
  have balance := card_cut_union_disjoint A dis
  omega

/-- If the union has cut size at most two, the auxiliary shore already
contains every vertex of the exterior. -/
theorem C4C.fourPole_exhaust (h : C4C A) (hX : X ⊆ supp A) (large : 2 ≤ X.card)
    (four : (cut A X).card = 4) (hW : W ⊆ supp A \ X) (pair : 2 ≤ W.card)
    {t u : ℕ} (used : u ≤ (cut A X ∩ cut A W).card) (budget : (cut A W).card ≤ t + u)
    (tight : t + 2 ≤ u) : W = supp A \ X := by
  have bound := (h.fourPole_budget hX large four hW pair used budget).2
  have sub : X ∪ W ⊆ supp A :=
    Finset.union_subset hX fun _ hw => (Finset.mem_sdiff.1 (hW hw)).1
  have cover : X ∪ W = supp A := by
    by_contra hn
    have ne : (X ∪ W).Nonempty :=
      (Finset.card_pos.1 (show 0 < X.card by omega)).mono Finset.subset_union_left
    have := h.three _ (Finset.ssubset_iff_subset_ne.2 ⟨sub, hn⟩) ne
    omega
  refine Finset.Subset.antisymm hW fun v hv => ?_
  obtain ⟨hvA, hvX⟩ := Finset.mem_sdiff.1 hv
  rw [← cover] at hvA
  exact (Finset.mem_union.1 hvA).resolve_left hvX

end Seven
