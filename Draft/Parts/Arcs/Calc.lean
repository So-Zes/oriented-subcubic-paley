module

public import Draft.Parts.Basic

@[expose] public section

/-!
# Calculus of arc sets

Neighbours, support, degrees, deletion, cuts: the rules under unions, insertion and deletion, the count of
incidences, submodularity.

Names: `nbs A v` is the finite set of neighbours of `v`, `inside A X` the set of arcs with both ends in `X`.
-/
namespace Seven

section Calc
variable {V : Type*} [DecidableEq V] {A B : Finset (V × V)} {X Y : Finset V} {u v w x y : V} {e : V × V}

/-- the neighbours of a vertex as a finite set -/
def nbs (A : Finset (V × V)) (v : V) : Finset V :=
  (A.filter fun e => e.1 = v).image Prod.snd ∪ (A.filter fun e => e.2 = v).image Prod.fst

/-- the arcs with both ends in X -/
def inside (A : Finset (V × V)) (X : Finset V) : Finset (V × V) := A.filter fun e => e.1 ∈ X ∧ e.2 ∈ X

instance decidableNb (A : Finset (V × V)) (u v : V) : Decidable (Nb A u v) :=
  inferInstanceAs (Decidable ((u, v) ∈ A ∨ (v, u) ∈ A))

/-! ### neighbours -/

omit [DecidableEq V] in
theorem nb_comm : Nb A u v ↔ Nb A v u := or_comm
omit [DecidableEq V] in
theorem Nb.symm (h : Nb A u v) : Nb A v u := Or.symm h
omit [DecidableEq V] in
theorem Nb.of_mem (h : (u, v) ∈ A) : Nb A u v := Or.inl h
omit [DecidableEq V] in
theorem Nb.of_mem' (h : (v, u) ∈ A) : Nb A u v := Or.inr h
omit [DecidableEq V] in
theorem Nb.mono (s : A ⊆ B) (h : Nb A u v) : Nb B u v := h.imp (@s _) (@s _)

omit [DecidableEq V] in
@[simp] theorem not_nb_empty : ¬ Nb (∅ : Finset (V × V)) u v := by simp [Nb]
@[simp] theorem nb_union : Nb (A ∪ B) u v ↔ Nb A u v ∨ Nb B u v := by
  simp only [Nb, Finset.mem_union]; tauto
@[simp] theorem nb_singleton : Nb {(x, y)} u v ↔ (u = x ∧ v = y) ∨ (u = y ∧ v = x) := by
  simp only [Nb, Finset.mem_singleton, Prod.mk.injEq]; tauto
@[simp] theorem nb_insert : Nb (insert (x, y) A) u v ↔ (u = x ∧ v = y) ∨ (u = y ∧ v = x) ∨ Nb A u v := by
  simp only [Nb, Finset.mem_insert, Prod.mk.injEq]; tauto
@[simp] theorem mem_nbs : w ∈ nbs A v ↔ Nb A v w := by
  simp only [nbs, Nb, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Prod.exists, exists_and_right,
    exists_eq_right]

/-! ### support -/

theorem mem_supp : v ∈ supp A ↔ ∃ w, Nb A v w := by
  simp only [supp, Nb, Finset.mem_union, Finset.mem_image, Prod.exists, exists_and_right, exists_eq_right,
    exists_or]

theorem fst_mem_supp (h : e ∈ A) : e.1 ∈ supp A := mem_supp.2 ⟨e.2, Or.inl h⟩
theorem snd_mem_supp (h : e ∈ A) : e.2 ∈ supp A := mem_supp.2 ⟨e.1, Or.inr h⟩
theorem left_mem_supp (h : (u, v) ∈ A) : u ∈ supp A := mem_supp.2 ⟨v, Or.inl h⟩
theorem right_mem_supp (h : (u, v) ∈ A) : v ∈ supp A := mem_supp.2 ⟨u, Or.inr h⟩
theorem Nb.left_mem (h : Nb A u v) : u ∈ supp A := mem_supp.2 ⟨v, h⟩
theorem Nb.right_mem (h : Nb A u v) : v ∈ supp A := mem_supp.2 ⟨u, h.symm⟩
theorem supp_mono (s : A ⊆ B) : supp A ⊆ supp B := fun v h => by
  obtain ⟨w, h⟩ := mem_supp.1 h; exact (h.mono s).left_mem

@[simp] theorem supp_empty : supp (∅ : Finset (V × V)) = ∅ := rfl
@[simp] theorem supp_union : supp (A ∪ B) = supp A ∪ supp B := by
  ext v; simp only [Finset.mem_union, mem_supp, nb_union, exists_or]
@[simp] theorem supp_singleton : supp {(x, y)} = {x, y} := by
  ext v; simp [supp]
@[simp] theorem supp_insert : supp (insert (x, y) A) = {x, y} ∪ supp A := by
  rw [Finset.insert_eq, supp_union, supp_singleton]

theorem supp_eq_empty : supp A = ∅ ↔ A = ∅ := by
  constructor
  · intro h
    by_contra c
    obtain ⟨e, he⟩ := Finset.nonempty_iff_ne_empty.2 c
    have := fst_mem_supp he
    simp [h] at this
  · rintro rfl; rfl

/-! ### degree -/

theorem deg_eq_sum (A : Finset (V × V)) (v : V) :
    deg A v = ∑ e ∈ A, ((if e.1 = v then 1 else 0) + if e.2 = v then 1 else 0) := by
  rw [Finset.sum_add_distrib, deg, Finset.card_filter, Finset.card_filter]

theorem deg_mono (s : A ⊆ B) (v : V) : deg A v ≤ deg B v := by
  rw [deg_eq_sum, deg_eq_sum]; exact Finset.sum_le_sum_of_subset s

@[simp] theorem deg_empty : deg (∅ : Finset (V × V)) v = 0 := rfl
@[simp] theorem deg_singleton : deg {(x, y)} v = (if x = v then 1 else 0) + if y = v then 1 else 0 := by
  simp [deg_eq_sum]
theorem deg_union (d : Disjoint A B) (v : V) : deg (A ∪ B) v = deg A v + deg B v := by
  simp only [deg_eq_sum, Finset.sum_union d]
theorem deg_union_le (A B : Finset (V × V)) (v : V) : deg (A ∪ B) v ≤ deg A v + deg B v := by
  have := Finset.sum_union_inter (s₁ := A) (s₂ := B)
    (f := fun e : V × V => (if e.1 = v then 1 else 0) + if e.2 = v then 1 else 0)
  simp only [deg_eq_sum]; omega
theorem deg_insert (h : (x, y) ∉ A) (v : V) :
    deg (insert (x, y) A) v = (if x = v then 1 else 0) + (if y = v then 1 else 0) + deg A v := by
  rw [deg_eq_sum, Finset.sum_insert h, ← deg_eq_sum]
theorem deg_insert_le (A : Finset (V × V)) (x y v : V) :
    deg (insert (x, y) A) v ≤ (if x = v then 1 else 0) + (if y = v then 1 else 0) + deg A v := by
  rw [Finset.insert_eq]; exact (deg_union_le _ _ _).trans (by simp)

theorem deg_pos : 0 < deg A v ↔ v ∈ supp A := by
  rw [mem_supp, deg, Nat.add_pos_iff_pos_or_pos, Finset.card_pos, Finset.card_pos]
  constructor
  · rintro (⟨⟨a, b⟩, h⟩ | ⟨⟨a, b⟩, h⟩)
    · obtain ⟨h', rfl⟩ := Finset.mem_filter.1 h; exact ⟨b, Or.inl h'⟩
    · obtain ⟨h', rfl⟩ := Finset.mem_filter.1 h; exact ⟨a, Or.inr h'⟩
  · rintro ⟨w, h | h⟩
    · exact Or.inl ⟨(v, w), by simp [h]⟩
    · exact Or.inr ⟨(w, v), by simp [h]⟩
theorem deg_eq_zero : deg A v = 0 ↔ v ∉ supp A := by rw [← deg_pos]; omega

/-! ### orientation -/

omit [DecidableEq V] in
theorem Oriented.mono (s : A ⊆ B) (o : Oriented B) : Oriented A := fun u v h k => o u v (s h) (s k)
omit [DecidableEq V] in
theorem Oriented.ne (o : Oriented A) (h : (u, v) ∈ A) : u ≠ v := by rintro rfl; exact o _ _ h h
omit [DecidableEq V] in
theorem Oriented.ne_of_nb (o : Oriented A) (h : Nb A u v) : u ≠ v :=
  h.elim o.ne fun h => (o.ne h).symm
omit [DecidableEq V] in
theorem Oriented.not_nb_self (o : Oriented A) : ¬ Nb A v v := fun h => o.ne_of_nb h rfl
omit [DecidableEq V] in
theorem oriented_empty : Oriented (∅ : Finset (V × V)) := fun _ _ h => by simp at h
theorem oriented_union : Oriented (A ∪ B) ↔ Oriented A ∧ Oriented B ∧ ∀ u v, (u, v) ∈ A → (v, u) ∉ B := by
  simp only [Oriented, Finset.mem_union, not_or]
  constructor
  · exact fun h => ⟨fun u v k => (h u v (Or.inl k)).1, fun u v k => (h u v (Or.inr k)).2,
      fun u v k => (h u v (Or.inl k)).2⟩
  · rintro ⟨a, b, c⟩ u v (h | h)
    · exact ⟨a u v h, c u v h⟩
    · exact ⟨fun k => c v u k h, b u v h⟩
theorem oriented_insert : Oriented (insert (x, y) A) ↔ x ≠ y ∧ (y, x) ∉ A ∧ Oriented A := by
  rw [Finset.insert_eq, oriented_union]
  simp only [Oriented, Finset.mem_singleton, Prod.mk.injEq]
  constructor
  · rintro ⟨a, b, c⟩
    exact ⟨fun h => a x y ⟨rfl, rfl⟩ ⟨h.symm, h⟩, c x y ⟨rfl, rfl⟩, b⟩
  · rintro ⟨a, b, c⟩
    exact ⟨fun u v h k => a (h.1.symm.trans k.2), c, fun u v h => by rw [h.1, h.2]; exact b⟩

theorem deg_eq_card_nbs (o : Oriented A) (v : V) : deg A v = (nbs A v).card := by
  unfold nbs deg
  rw [Finset.card_union_of_disjoint, Finset.card_image_of_injOn, Finset.card_image_of_injOn]
  · rintro ⟨a, b⟩ h ⟨c, d⟩ k r
    simp only [Finset.coe_filter, Set.mem_ofPred_eq] at h k r
    rw [Prod.mk.injEq]; exact ⟨r, h.2.trans k.2.symm⟩
  · rintro ⟨a, b⟩ h ⟨c, d⟩ k r
    simp only [Finset.coe_filter, Set.mem_ofPred_eq] at h k r
    rw [Prod.mk.injEq]; exact ⟨h.2.trans k.2.symm, r⟩
  · rw [Finset.disjoint_left]
    simp only [Finset.mem_image, Finset.mem_filter, Prod.exists, not_exists, not_and]
    rintro w ⟨a, b, ⟨h, rfl⟩, rfl⟩ c d ⟨k, rfl⟩ rfl
    exact o _ _ h k

/-! ### the size bound of degrees -/

theorem Subcubic.mono (s : A ⊆ B) (d : Subcubic B) : Subcubic A := fun v => (deg_mono s v).trans (d v)

/-- enough to look at the support -/
theorem subcubic_of_supp (h : ∀ v ∈ supp A, deg A v ≤ 3) : Subcubic A := fun v => by
  by_cases k : v ∈ supp A
  · exact h v k
  · rw [deg_eq_zero.2 k]; omega

/-! ### deletion -/

@[simp] theorem mem_del : e ∈ del A X ↔ e ∈ A ∧ e.1 ∉ X ∧ e.2 ∉ X := Finset.mem_filter
@[simp] theorem mem_cut : e ∈ cut A X ↔ e ∈ A ∧ ¬(e.1 ∈ X ↔ e.2 ∈ X) := Finset.mem_filter
@[simp] theorem mem_inside : e ∈ inside A X ↔ e ∈ A ∧ e.1 ∈ X ∧ e.2 ∈ X := Finset.mem_filter

theorem del_subset : del A X ⊆ A := Finset.filter_subset _ _
theorem cut_subset : cut A X ⊆ A := Finset.filter_subset _ _
theorem inside_subset : inside A X ⊆ A := Finset.filter_subset _ _

@[simp] theorem nb_del : Nb (del A X) u v ↔ Nb A u v ∧ u ∉ X ∧ v ∉ X := by
  simp only [Nb, mem_del]; tauto
@[simp] theorem nb_inside : Nb (inside A X) u v ↔ Nb A u v ∧ u ∈ X ∧ v ∈ X := by
  simp only [Nb, mem_inside]; tauto

theorem supp_del : supp (del A X) ⊆ supp A \ X := fun v h => by
  obtain ⟨w, h⟩ := mem_supp.1 h
  rw [nb_del] at h
  exact Finset.mem_sdiff.2 ⟨h.1.left_mem, h.2.1⟩
theorem not_mem_supp_del (h : v ∈ X) : v ∉ supp (del A X) := fun k =>
  (Finset.mem_sdiff.1 (supp_del k)).2 h
theorem supp_inside : supp (inside A X) ⊆ supp A ∩ X := fun v h => by
  obtain ⟨w, h⟩ := mem_supp.1 h
  rw [nb_inside] at h
  exact Finset.mem_inter.2 ⟨h.1.left_mem, h.2.1⟩

theorem del_mono (s : A ⊆ B) : del A X ⊆ del B X := Finset.filter_subset_filter _ s
theorem del_anti (s : X ⊆ Y) : del A Y ⊆ del A X := fun e h => by
  rw [mem_del] at h ⊢; exact ⟨h.1, fun k => h.2.1 (s k), fun k => h.2.2 (s k)⟩
@[simp] theorem del_empty : del A ∅ = A := by ext e; simp
@[simp] theorem empty_del : del (∅ : Finset (V × V)) X = ∅ := rfl
theorem del_del : del (del A X) Y = del A (X ∪ Y) := by
  ext e; simp only [mem_del, Finset.mem_union, not_or]; tauto
theorem del_union : del (A ∪ B) X = del A X ∪ del B X := Finset.filter_union _ _ _
theorem del_eq_self (h : Disjoint (supp A) X) : del A X = A :=
  Finset.filter_eq_self.2 fun _ he =>
    ⟨Finset.disjoint_left.1 h (fst_mem_supp he), Finset.disjoint_left.1 h (snd_mem_supp he)⟩
theorem del_inter_supp : del A (X ∩ supp A) = del A X := by
  ext e
  simp only [mem_del, Finset.mem_inter, not_and]
  constructor
  · exact fun h => ⟨h.1, fun k => h.2.1 k (fst_mem_supp h.1), fun k => h.2.2 k (snd_mem_supp h.1)⟩
  · exact fun h => ⟨h.1, fun k => absurd k h.2.1, fun k => absurd k h.2.2⟩
/-- the arcs inside X are what remains after the deletion of the other vertices -/
theorem inside_eq_del : inside A X = del A (supp A \ X) := by
  ext e
  simp only [mem_inside, mem_del, Finset.mem_sdiff, not_and, not_not]
  constructor
  · exact fun h => ⟨h.1, fun _ => h.2.1, fun _ => h.2.2⟩
  · exact fun h => ⟨h.1, h.2.1 (fst_mem_supp h.1), h.2.2 (snd_mem_supp h.1)⟩

theorem Oriented.del (o : Oriented A) (X : Finset V) : Oriented (del A X) := o.mono del_subset
theorem Subcubic.del (d : Subcubic A) (X : Finset V) : Subcubic (del A X) := d.mono del_subset

@[simp] theorem nbs_del : nbs (del A X) v = if v ∈ X then ∅ else nbs A v \ X := by
  ext w
  by_cases h : v ∈ X <;> simp [h]
@[simp] theorem nbs_inside : nbs (inside A X) v = if v ∈ X then nbs A v ∩ X else ∅ := by
  ext w
  by_cases h : v ∈ X <;> simp [h]

/-- the degree after a deletion -/
theorem deg_del (o : Oriented A) (h : v ∉ X) : deg (del A X) v + (nbs A v ∩ X).card = deg A v := by
  rw [deg_eq_card_nbs (o.del X), deg_eq_card_nbs o, nbs_del, ite_eq_right h]
  exact Finset.card_sdiff_add_card_inter _ _

/-- an outer neighbour of the deleted set has a free place -/
theorem deg_del_lt (o : Oriented A) (h : v ∉ X) (hx : x ∈ X) (n : Nb A v x) : deg (del A X) v < deg A v := by
  have := deg_del o h
  have : 0 < (nbs A v ∩ X).card := Finset.card_pos.2 ⟨x, by simp [n, hx]⟩
  omega
theorem deg_del_le_two (o : Oriented A) (d : Subcubic A) (h : v ∉ X) (hx : x ∈ X) (n : Nb A v x) :
    deg (del A X) v ≤ 2 := by
  have := deg_del_lt o h hx n; have := d v; omega

/-! ### order -/

theorem card_supp_del : (supp (del A X)).card + (supp A ∩ X).card ≤ (supp A).card := by
  have := Finset.card_le_card (supp_del (A := A) (X := X))
  have := Finset.card_sdiff_add_card_inter (supp A) X
  omega
theorem card_supp_del' (h : X ⊆ supp A) : (supp (del A X)).card + X.card ≤ (supp A).card := by
  have := card_supp_del (A := A) (X := X); rwa [Finset.inter_eq_right.2 h] at this
theorem card_supp_del_lt (h : X ⊆ supp A) (n : X.Nonempty) : (supp (del A X)).card < (supp A).card := by
  have := card_supp_del' h; have := Finset.card_pos.2 n; omega

/-! ### counting incidences -/

theorem card_inside (A : Finset (V × V)) (X : Finset V) :
    (inside A X).card = ∑ e ∈ A, if e.1 ∈ X ∧ e.2 ∈ X then 1 else 0 := Finset.card_filter _ _
theorem card_cut (A : Finset (V × V)) (X : Finset V) :
    (cut A X).card = ∑ e ∈ A, if ¬(e.1 ∈ X ↔ e.2 ∈ X) then 1 else 0 := Finset.card_filter _ _
theorem sum_deg_eq (A : Finset (V × V)) (X : Finset V) :
    ∑ v ∈ X, deg A v = ∑ e ∈ A, ((if e.1 ∈ X then 1 else 0) + if e.2 ∈ X then 1 else 0) := by
  simp only [deg_eq_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq]

/-- every arc inside X is counted twice, every arc of the cut once -/
theorem sum_deg (A : Finset (V × V)) (X : Finset V) :
    ∑ v ∈ X, deg A v = 2 * (inside A X).card + (cut A X).card := by
  rw [sum_deg_eq, card_inside, card_cut, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  by_cases a : e.1 ∈ X <;> by_cases b : e.2 ∈ X <;> simp [a, b]

theorem inside_supp : inside A (supp A) = A :=
  Finset.filter_eq_self.2 fun _ h => ⟨fst_mem_supp h, snd_mem_supp h⟩
theorem cut_supp : cut A (supp A) = ∅ :=
  Finset.filter_eq_empty_iff.2 fun _ h k => k (by simp [fst_mem_supp h, snd_mem_supp h])
@[simp] theorem cut_empty : cut A ∅ = ∅ := by ext e; simp
theorem sum_deg_supp (A : Finset (V × V)) : ∑ v ∈ supp A, deg A v = 2 * A.card := by
  rw [sum_deg, inside_supp, cut_supp]; rfl

/-- the same count when all degrees in X are three -/
theorem cubic_cut (c : ∀ v ∈ X, deg A v = 3) : 3 * X.card = 2 * (inside A X).card + (cut A X).card := by
  rw [← sum_deg, Finset.sum_congr rfl c]; simp [mul_comm]
theorem subcubic_cut (d : Subcubic A) (X : Finset V) :
    2 * (inside A X).card + (cut A X).card ≤ 3 * X.card := by
  rw [← sum_deg]
  exact (Finset.sum_le_sum fun v _ => d v).trans (by simp [mul_comm])
theorem cubic_card (c : ∀ v ∈ supp A, deg A v = 3) : 3 * (supp A).card = 2 * A.card := by
  have := cubic_cut c; rw [inside_supp, cut_supp] at this; simpa using this
theorem cubic_even (c : ∀ v ∈ supp A, deg A v = 3) : Even (supp A).card := by
  have := cubic_card c; rw [Nat.even_iff]; omega
theorem cubic_cut_parity (c : ∀ v ∈ X, deg A v = 3) : (cut A X).card % 2 = X.card % 2 := by
  have := cubic_cut c; omega

/-! ### cuts -/

theorem cut_mono (s : A ⊆ B) : cut A X ⊆ cut B X := Finset.filter_subset_filter _ s
theorem cut_union_arcs : cut (A ∪ B) X = cut A X ∪ cut B X := Finset.filter_union _ _ _
theorem cut_compl : cut A (supp A \ X) = cut A X := by
  ext e
  simp only [mem_cut, Finset.mem_sdiff]
  refine and_congr_right fun h => ?_
  have := fst_mem_supp h; have := snd_mem_supp h; tauto
theorem cut_inter_supp : cut A (X ∩ supp A) = cut A X := by
  ext e
  simp only [mem_cut, Finset.mem_inter]
  refine and_congr_right fun h => ?_
  have := fst_mem_supp h; have := snd_mem_supp h; tauto

/-- the cut function is submodular -/
theorem cut_submodular (A : Finset (V × V)) (X Y : Finset V) :
    (cut A (X ∪ Y)).card + (cut A (X ∩ Y)).card ≤ (cut A X).card + (cut A Y).card := by
  simp only [card_cut, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun e _ => ?_
  by_cases a : e.1 ∈ X <;> by_cases b : e.2 ∈ X <;> by_cases c : e.1 ∈ Y <;> by_cases d : e.2 ∈ Y <;>
    simp [a, b, c, d]
/-- the same for the two differences -/
theorem cut_posimodular (A : Finset (V × V)) (X Y : Finset V) :
    (cut A (X \ Y)).card + (cut A (Y \ X)).card ≤ (cut A X).card + (cut A Y).card := by
  simp only [card_cut, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun e _ => ?_
  by_cases a : e.1 ∈ X <;> by_cases b : e.2 ∈ X <;> by_cases c : e.1 ∈ Y <;> by_cases d : e.2 ∈ Y <;>
    simp [a, b, c, d]
theorem cut_union_le (A : Finset (V × V)) (X Y : Finset V) :
    (cut A (X ∪ Y)).card ≤ (cut A X).card + (cut A Y).card := by
  have := cut_submodular A X Y; omega

/-- the arcs at a vertex are its degree many, and the others survive its deletion -/
theorem card_del_singleton (o : Oriented A) (v : V) : (del A {v}).card + deg A v = A.card := by
  rw [deg_eq_sum, del, Finset.card_filter, ← Finset.sum_add_distrib, Finset.card_eq_sum_ones]
  refine Finset.sum_congr rfl fun e h => ?_
  have := o.ne (u := e.1) (v := e.2) h
  by_cases a : e.1 = v <;> by_cases b : e.2 = v <;> simp [a, b]
  exact this (a.trans b.symm)

theorem inside_insert_card (o : Oriented A) (h : v ∉ X) :
    (inside A (insert v X)).card = (inside A X).card + (nbs A v ∩ X).card := by
  have k := card_del_singleton (o.mono (inside_subset (X := insert v X))) v
  have e : del (inside A (insert v X)) {v} = inside A X := by
    ext e
    simp only [mem_del, mem_inside, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨a, b, c⟩, d, f⟩; exact ⟨a, b.resolve_left d, c.resolve_left f⟩
    · rintro ⟨a, b, c⟩
      exact ⟨⟨a, Or.inr b, Or.inr c⟩, fun d => h (d ▸ b), fun d => h (d ▸ c)⟩
  have n : nbs A v ∩ insert v X = nbs A v ∩ X := by
    ext w
    simp only [Finset.mem_inter, Finset.mem_insert, mem_nbs]
    constructor
    · rintro ⟨a, rfl | b⟩
      · exact absurd a o.not_nb_self
      · exact ⟨a, b⟩
    · exact fun a => ⟨a.1, Or.inr a.2⟩
  rw [e, deg_eq_card_nbs (o.mono inside_subset), nbs_inside, ite_eq_left (Finset.mem_insert_self _ _), n] at k
  exact k.symm

/-- adding one vertex to a set -/
theorem cut_insert (o : Oriented A) (h : v ∉ X) :
    (cut A (insert v X)).card + 2 * (nbs A v ∩ X).card = (cut A X).card + deg A v := by
  have a := sum_deg A X
  have b := sum_deg A (insert v X)
  rw [Finset.sum_insert h, inside_insert_card o h] at b
  omega
/-- removing one vertex from a set -/
theorem cut_erase (o : Oriented A) (h : v ∈ X) :
    (cut A X).card + 2 * (nbs A v ∩ X).card = (cut A (X.erase v)).card + deg A v := by
  have a := cut_insert o (Finset.notMem_erase v X)
  rw [Finset.insert_erase h] at a
  have n : nbs A v ∩ X.erase v = nbs A v ∩ X := by
    ext w
    simp only [Finset.mem_inter, Finset.mem_erase, mem_nbs]
    exact ⟨fun k => ⟨k.1, k.2.2⟩, fun k => ⟨k.1, (o.ne_of_nb k.1).symm, k.2⟩⟩
  rwa [n] at a
theorem cut_singleton (o : Oriented A) (v : V) : (cut A {v}).card = deg A v := by
  have := cut_insert (X := ∅) o (Finset.notMem_empty v)
  simpa using this

/-- the cut, counted from inside -/
theorem card_cut_eq_sum (o : Oriented A) (X : Finset V) : (cut A X).card = ∑ v ∈ X, (nbs A v \ X).card := by
  have a := sum_deg A X
  have b := sum_deg (inside A X) X
  have c : inside (inside A X) X = inside A X := by ext e; simp only [mem_inside]; tauto
  have d : cut (inside A X) X = ∅ := by
    ext e; simp only [mem_cut, mem_inside, Finset.notMem_empty, iff_false]; tauto
  rw [c, d, Finset.card_empty, Nat.add_zero] at b
  rw [← b] at a
  have s : ∑ v ∈ X, deg A v = ∑ v ∈ X, deg (inside A X) v + ∑ v ∈ X, (nbs A v \ X).card := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v hv => ?_
    rw [deg_eq_card_nbs o, deg_eq_card_nbs (o.mono inside_subset), nbs_inside, ite_eq_left hv,
      Nat.add_comm, Finset.card_sdiff_add_card_inter]
  omega

/-! ### girth -/

omit [DecidableEq V] in
theorem Girth5.mono (s : A ⊆ B) (g : Girth5 B) : Girth5 A :=
  ⟨fun a b c h k l => g.three a b c (h.mono s) (k.mono s) (l.mono s),
   fun a b c d p q h k l m => g.four a b c d p q (h.mono s) (k.mono s) (l.mono s) (m.mono s)⟩
theorem Girth5.del (g : Girth5 A) (X : Finset V) : Girth5 (del A X) := g.mono del_subset

omit [DecidableEq V] in
/-- two vertices have at most one common neighbour -/
theorem Girth5.unique (g : Girth5 A) (n : u ≠ v) (a : Nb A u x) (b : Nb A v x) (c : Nb A u y) (d : Nb A v y) :
    x = y := by
  by_contra h
  exact g.four u x v y n h a b.symm d c.symm

/-! ### fresh names -/

omit [DecidableEq V] in
theorem exists_fresh [Infinite V] (S : Finset V) : ∃ z, z ∉ S := Infinite.exists_notMem_finset S
theorem exists_fresh_embedding (S : Finset ℕ) (k : ℕ) : ∃ g : Fin k ↪ ℕ, ∀ i, g i ∉ S := by
  refine ⟨⟨fun i => S.sup id + 1 + i, fun i j h => by simpa [Fin.ext_iff] using h⟩, fun i h => ?_⟩
  have := Finset.le_sup (f := id) h
  change S.sup id + 1 + (i : ℕ) ≤ S.sup id at this
  omega

end Calc
end Seven
