module

public import Draft.Parts.Arcs.Vertex

@[expose] public section

/-!
# Contraction of a vertex set to one new vertex

`collapse A X z s`: delete X, add the new vertex z and one arc between z and every outer neighbour w of X, from z
to w if `s w = true`, from w to z otherwise.  (Used for three-sums: X with a cut of three arcs.)

If z is fresh and every outer neighbour has exactly one neighbour in X:
* `nb_collapse`, `oriented_collapse`, `deg_collapse_new`, `deg_collapse_old`, `supp_collapse`;
* `card_cut_collapse`: the cut of a set Y in the contraction has the size of the cut of `lift X z Y` in A
  (z replaced by X), so cut conditions are transported.
-/
namespace Seven

section Collapse
variable {V : Type*} [DecidableEq V] {A : Finset (V × V)} {X Y : Finset V} {z u v w : V} {s : V → Bool}

/-- the end outside X of an arc of the cut -/
def outer (X : Finset V) (e : V × V) : V := if e.1 ∈ X then e.2 else e.1
/-- the outer neighbours of X -/
def outers (A : Finset (V × V)) (X : Finset V) : Finset V := (cut A X).image (outer X)
/-- the new arc at the outer neighbour w -/
def newArc (z : V) (s : V → Bool) (w : V) : V × V := if s w then (z, w) else (w, z)
/-- contract X to z -/
def collapse (A : Finset (V × V)) (X : Finset V) (z : V) (s : V → Bool) : Finset (V × V) :=
  del A X ∪ (outers A X).image (newArc z s)
/-- replace z by X -/
def lift (X : Finset V) (z : V) (Y : Finset V) : Finset V := if z ∈ Y then Y.erase z ∪ X else Y \ X

theorem outer_not_mem {e : V × V} (h : e ∈ cut A X) : outer X e ∉ X := by
  obtain ⟨_, c⟩ := mem_cut.1 h
  unfold outer; split_ifs with k <;> tauto
theorem outer_mem_supp {e : V × V} (h : e ∈ cut A X) : outer X e ∈ supp A := by
  unfold outer; split_ifs
  · exact snd_mem_supp (cut_subset h)
  · exact fst_mem_supp (cut_subset h)
theorem mem_outers : w ∈ outers A X ↔ w ∉ X ∧ ∃ x ∈ X, Nb A w x := by
  simp only [outers, Finset.mem_image]
  constructor
  · rintro ⟨⟨a, b⟩, h, rfl⟩
    obtain ⟨h, c⟩ := mem_cut.1 h
    unfold outer
    by_cases ha : a ∈ X
    · have hb : b ∉ X := by tauto
      simp only [ha, ↓reduceIte]
      exact ⟨hb, a, ha, Or.inr h⟩
    · have hb : b ∈ X := by tauto
      simp only [ha, ↓reduceIte, not_false_eq_true, true_and]
      exact ⟨b, hb, Or.inl h⟩
  · rintro ⟨hw, x, hx, h | h⟩
    · exact ⟨(w, x), mem_cut.2 ⟨h, by simp [hw, hx]⟩, by simp [outer, hw]⟩
    · exact ⟨(x, w), mem_cut.2 ⟨h, by simp [hw, hx]⟩, by simp [outer, hx]⟩

theorem nb_newArc : Nb {newArc z s w} u v ↔ (u = z ∧ v = w) ∨ (u = w ∧ v = z) := by
  unfold newArc
  split_ifs
  · exact nb_singleton
  · rw [nb_singleton]; exact or_comm

theorem nb_collapse : Nb (collapse A X z s) u v ↔
    Nb (del A X) u v ∨ (u = z ∧ v ∈ outers A X) ∨ (v = z ∧ u ∈ outers A X) := by
  have key : ∀ a b, (a, b) ∈ (outers A X).image (newArc z s) ↔
      (a = z ∧ b ∈ outers A X ∧ s b = true) ∨ (b = z ∧ a ∈ outers A X ∧ s a = false) := by
    intro a b
    simp only [Finset.mem_image, newArc]
    constructor
    · rintro ⟨w, hw, e⟩
      by_cases k : s w = true
      · rw [ite_eq_left k, Prod.mk.injEq] at e; obtain ⟨rfl, rfl⟩ := e; exact Or.inl ⟨rfl, hw, k⟩
      · rw [ite_eq_right k, Prod.mk.injEq] at e; obtain ⟨rfl, rfl⟩ := e
        exact Or.inr ⟨rfl, hw, by simpa using k⟩
    · rintro (⟨rfl, hb, k⟩ | ⟨rfl, ha, k⟩)
      · exact ⟨b, hb, by simp [k]⟩
      · exact ⟨a, ha, by simp [k]⟩
  simp only [Nb, collapse, Finset.mem_union, key]
  constructor
  · rintro ((h | h) | (h | h))
    · exact Or.inl (Or.inl h)
    · rcases h with ⟨rfl, h, _⟩ | ⟨rfl, h, _⟩
      · exact Or.inr (Or.inl ⟨rfl, h⟩)
      · exact Or.inr (Or.inr ⟨rfl, h⟩)
    · exact Or.inl (Or.inr h)
    · rcases h with ⟨rfl, h, _⟩ | ⟨rfl, h, _⟩
      · exact Or.inr (Or.inr ⟨rfl, h⟩)
      · exact Or.inr (Or.inl ⟨rfl, h⟩)
  · rintro (h | ⟨rfl, h⟩ | ⟨rfl, h⟩)
    · exact h.imp Or.inl Or.inl
    · cases s v
      · exact Or.inr (Or.inr (Or.inr ⟨rfl, h, rfl⟩))
      · exact Or.inl (Or.inr (Or.inl ⟨rfl, h, rfl⟩))
    · cases s u
      · exact Or.inl (Or.inr (Or.inr ⟨rfl, h, rfl⟩))
      · exact Or.inr (Or.inr (Or.inl ⟨rfl, h, rfl⟩))

theorem not_mem_outers_of_fresh (hz : z ∉ supp A) : z ∉ outers A X := fun h => by
  obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 h
  exact hz (outer_mem_supp he)

theorem oriented_collapse (o : Oriented A) (hz : z ∉ supp A) : Oriented (collapse A X z s) := by
  have zd : z ∉ supp (del A X) := fun k => hz (supp_mono del_subset k)
  have zo := not_mem_outers_of_fresh (X := X) hz
  rw [collapse, oriented_union]
  refine ⟨o.del X, fun a b h k => ?_, fun a b h k => ?_⟩
  · obtain ⟨w, hw, e⟩ := Finset.mem_image.1 h
    obtain ⟨w', hw', e'⟩ := Finset.mem_image.1 k
    have wz : w ≠ z := fun r => zo (r ▸ hw)
    have wz' : w' ≠ z := fun r => zo (r ▸ hw')
    unfold newArc at e e'
    split_ifs at e e' <;> simp only [Prod.mk.injEq] at e e' <;> simp_all
  · obtain ⟨w, hw, e⟩ := Finset.mem_image.1 k
    unfold newArc at e
    split_ifs at e <;> simp only [Prod.mk.injEq] at e <;> obtain ⟨rfl, rfl⟩ := e
    · exact zd (right_mem_supp h)
    · exact zd (left_mem_supp h)

/-- the degree of the new vertex is the number of outer neighbours -/
theorem deg_collapse_new (o : Oriented A) (hz : z ∉ supp A) : deg (collapse A X z s) z = (outers A X).card := by
  rw [deg_eq_card_nbs (oriented_collapse o hz)]
  congr 1
  ext w
  rw [mem_nbs, nb_collapse]
  have zd : z ∉ supp (del A X) := fun k => hz (supp_mono del_subset k)
  have zo := not_mem_outers_of_fresh (X := X) hz
  constructor
  · rintro (h | ⟨_, h⟩ | ⟨rfl, h⟩)
    · exact absurd h.left_mem zd
    · exact h
    · exact absurd h zo
  · exact fun h => Or.inr (Or.inl ⟨rfl, h⟩)

/-- the degree of an old vertex outside X: one new arc for each outer neighbour -/
theorem deg_collapse_old (o : Oriented A) (hz : z ∉ supp A) (hvz : v ≠ z) :
    deg (collapse A X z s) v = deg (del A X) v + if v ∈ outers A X then 1 else 0 := by
  have zd : z ∉ supp (del A X) := fun k => hz (supp_mono del_subset k)
  rw [deg_eq_card_nbs (oriented_collapse o hz), deg_eq_card_nbs (o.del X)]
  have e : nbs (collapse A X z s) v = nbs (del A X) v ∪ if v ∈ outers A X then {z} else ∅ := by
    ext w
    simp only [mem_nbs, nb_collapse, Finset.mem_union]
    split_ifs with h <;> simp [hvz, h]
  rw [e, Finset.card_union_of_disjoint]
  · split_ifs <;> simp
  · split_ifs
    · exact Finset.disjoint_singleton_right.2 fun k => zd (mem_nbs.1 k).right_mem
    · exact Finset.disjoint_empty_right _

/-- If every outer neighbour has only one neighbour in X, old vertices keep their degrees. -/
theorem deg_collapse_eq (o : Oriented A) (hz : z ∉ supp A) (one : ∀ w, w ∉ X → (nbs A w ∩ X).card ≤ 1)
    (hv : v ∉ X) (hvz : v ≠ z) : deg (collapse A X z s) v = deg A v := by
  rw [deg_collapse_old o hz hvz, ← deg_del o hv]
  congr 1
  have := one v hv
  split_ifs with h
  · obtain ⟨_, x, hx, n⟩ := mem_outers.1 h
    have : 0 < (nbs A v ∩ X).card := Finset.card_pos.2 ⟨x, by simp [n, hx]⟩
    omega
  · symm
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro x hx
    simp only [Finset.mem_inter, mem_nbs] at hx
    exact h (mem_outers.2 ⟨hv, x, hx.2, hx.1⟩)

theorem supp_collapse (hn : (cut A X).Nonempty) : supp (collapse A X z s) = insert z (supp A \ X) := by
  ext v
  simp only [mem_supp, nb_collapse, Finset.mem_insert, Finset.mem_sdiff, nb_del]
  obtain ⟨e, he⟩ := hn
  constructor
  · rintro ⟨w, ⟨h, hv, _⟩ | ⟨rfl, _⟩ | ⟨_, h⟩⟩
    · exact Or.inr ⟨⟨w, h⟩, hv⟩
    · exact Or.inl rfl
    · obtain ⟨hv, x, _, n⟩ := mem_outers.1 h
      exact Or.inr ⟨⟨x, n⟩, hv⟩
  · rintro (rfl | ⟨⟨w, n⟩, hv⟩)
    · exact ⟨outer X e, Or.inr (Or.inl ⟨rfl, Finset.mem_image_of_mem _ he⟩)⟩
    · by_cases hw : w ∈ X
      · exact ⟨z, Or.inr (Or.inr ⟨rfl, mem_outers.2 ⟨hv, w, hw, n⟩⟩)⟩
      · exact ⟨w, Or.inl ⟨n, hv, hw⟩⟩

/-- the order of the contraction -/
theorem card_supp_collapse (hn : (cut A X).Nonempty) (hz : z ∉ supp A) (hX : X ⊆ supp A) :
    (supp (collapse A X z s)).card + X.card = (supp A).card + 1 := by
  rw [supp_collapse hn, Finset.card_insert_of_notMem (fun k => hz (Finset.mem_sdiff.1 k).1),
    Finset.card_sdiff_of_subset hX]
  have := Finset.card_le_card hX
  omega

/-- the cuts of the contraction are cuts of A -/
theorem card_cut_collapse (o : Oriented A) (hz : z ∉ supp A) (one : ∀ w, w ∉ X → (nbs A w ∩ X).card ≤ 1)
    (Y : Finset V) : (cut (collapse A X z s) Y).card = (cut A (lift X z Y)).card := by
  have zd : z ∉ supp (del A X) := fun k => hz (supp_mono del_subset k)
  have zo := not_mem_outers_of_fresh (X := X) hz
  -- the new arcs
  have disj : Disjoint (del A X) ((outers A X).image (newArc z s)) := by
    rw [Finset.disjoint_left]
    intro e h k
    obtain ⟨w, _, rfl⟩ := Finset.mem_image.1 k
    unfold newArc at h
    split_ifs at h
    · exact zd (left_mem_supp h)
    · exact zd (right_mem_supp h)
  have injN : Set.InjOn (newArc z s) (outers A X) := fun a ha b hb e => by
    unfold newArc at e
    split_ifs at e <;> simp only [Prod.mk.injEq] at e
    · exact e.2
    · exact absurd e.2.symm (fun k => zo (k ▸ ha))
    · exact absurd e.1 (fun k => zo (k ▸ ha))
    · exact e.1
  -- the outer end determines the arc of the cut
  have injO : Set.InjOn (outer X) (cut A X) := by
    intro e he f hf eq
    have ie : ∀ g ∈ cut A X, (if g.1 ∈ X then g.1 else g.2) ∈ X ∧
        Nb A (outer X g) (if g.1 ∈ X then g.1 else g.2) := fun g hg => by
      obtain ⟨hg, c⟩ := mem_cut.1 hg
      unfold outer
      split_ifs with k
      · exact ⟨k, Or.inr hg⟩
      · exact ⟨by tauto, Or.inl hg⟩
    obtain ⟨xe, ne⟩ := ie e he
    obtain ⟨xf, nf⟩ := ie f hf
    have w := outer_not_mem he
    rw [eq] at ne w
    have same : (if e.1 ∈ X then e.1 else e.2) = (if f.1 ∈ X then f.1 else f.2) := by
      have h1 := one _ w
      exact Finset.card_le_one.1 h1 _ (by simp [ne, xe]) _ (by simp [nf, xf])
    obtain ⟨a, b⟩ := e
    obtain ⟨c, d⟩ := f
    obtain ⟨he, ce⟩ := mem_cut.1 he
    obtain ⟨hf, cf⟩ := mem_cut.1 hf
    simp only [outer] at eq same ce cf
    by_cases ha : a ∈ X <;> by_cases hc : c ∈ X <;> simp only [ha, hc, ↓reduceIte] at eq same
    · rw [eq, same]
    · subst eq same; exact absurd hf (o _ _ he)
    · subst eq same; exact absurd hf (o _ _ he)
    · rw [eq, same]
  have m : ∀ v, v ∈ lift X z Y ↔ if v ∈ X then z ∈ Y else v ∈ Y ∧ v ≠ z := fun v => by
    unfold lift
    by_cases h : v ∈ X
    · by_cases k : z ∈ Y
      · simp [h, k]
      · simp [h, k]
    · by_cases k : z ∈ Y
      · simp [h, k, and_comm]
      · simp only [h, k, ↓reduceIte, Finset.mem_sdiff, not_false_eq_true, and_true]
        exact ⟨fun hv => ⟨hv, fun e => k (e ▸ hv)⟩, And.left⟩
  -- count arcs of A by their kind
  have split : A = del A X ∪ cut A X ∪ inside A X := by
    ext e
    simp only [Finset.mem_union, mem_del, mem_cut, mem_inside]
    tauto
  have d1 : Disjoint (del A X) (cut A X) := Finset.disjoint_left.2 fun e h k => by
    simp only [mem_del, mem_cut] at h k; tauto
  have d2 : Disjoint (del A X ∪ cut A X) (inside A X) := Finset.disjoint_left.2 fun e h k => by
    simp only [Finset.mem_union, mem_del, mem_cut, mem_inside] at h k; tauto
  rw [card_cut, card_cut, collapse, Finset.sum_union disj, Finset.sum_image injN]
  conv_rhs => rw [split, Finset.sum_union d2, Finset.sum_union d1]
  have zero : ∑ e ∈ inside A X, (if ¬(e.1 ∈ lift X z Y ↔ e.2 ∈ lift X z Y) then 1 else 0) = 0 :=
    Finset.sum_eq_zero fun e he => by
      obtain ⟨_, a, b⟩ := mem_inside.1 he
      simp [m, a, b]
  have old : ∀ e ∈ del A X, (if ¬(e.1 ∈ Y ↔ e.2 ∈ Y) then 1 else 0) =
      (if ¬(e.1 ∈ lift X z Y ↔ e.2 ∈ lift X z Y) then 1 else 0) := fun e he => by
    obtain ⟨h, a, b⟩ := mem_del.1 he
    have a' : e.1 ≠ z := fun r => hz (r ▸ fst_mem_supp h)
    have b' : e.2 ≠ z := fun r => hz (r ▸ snd_mem_supp h)
    simp [m, a, b, a', b']
  rw [zero, Nat.add_zero, Finset.sum_congr rfl old, outers, Finset.sum_image injO]
  congr 1
  have key : ∀ w, w ≠ z → w ∉ X → ∀ x ∈ X, (((newArc z s w).1 ∈ Y ↔ (newArc z s w).2 ∈ Y) ↔
      (x ∈ lift X z Y ↔ w ∈ lift X z Y)) := by
    intro w wz hw x hx
    rw [m x, m w, ite_eq_left hx, ite_eq_right hw, and_iff_left wz]
    unfold newArc
    split_ifs <;> dsimp only <;> tauto
  refine Finset.sum_congr rfl fun e he => ?_
  obtain ⟨_, c⟩ := mem_cut.1 he
  have wz : outer X e ≠ z := fun r => hz (r ▸ outer_mem_supp he)
  have w := outer_not_mem he
  by_cases ha : e.1 ∈ X
  · have oe : outer X e = e.2 := by unfold outer; exact ite_eq_left ha
    have k := key _ wz w e.1 ha
    rw [oe] at k ⊢
    simp only [k]
  · have hb : e.2 ∈ X := by tauto
    have oe : outer X e = e.1 := by unfold outer; exact ite_eq_right ha
    have k := (key _ wz w e.2 hb).trans iff_comm
    rw [oe] at k ⊢
    simp only [k]

end Collapse
end Seven
