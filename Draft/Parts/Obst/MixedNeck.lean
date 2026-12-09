module

public import Draft.Parts.Obst.LeafFix
public import Draft.Parts.Obst.MixedK4

@[expose] public section

/-!
# The step with vertices of degree two: necklaces

A chain with β end z' and equal labels contains, at its innermost level, the β piece u → z' → u' and a square
from u, u' to two vertices b, b' (`FB.leafy`). In a cubic graph without nontrivial cut of fewer than three arcs,
a necklace therefore has a leaf (`neck_leaf`): the centres u, u', the middle vertices z', b, b', and as outer
vertices z (the other β vertex) and the third neighbours of b and b'. By the leaf table, the cubic graph with
inequalities of a least graph has no leaf (`MixMin.no_leaf`).

`mixedNeck` proves `MixedNeck`, and `mixedStep` proves `MixedStep`.
-/
namespace Seven.Obst
open Seven

/-! ## The innermost square of a chain with a β end -/

/-- a β piece u → z → u' with a square from u, u' to b, b' -/
def Lf (z : ℕ) (A : Finset (ℕ × ℕ)) : Prop :=
  ∃ (r : Bool) (u u' b b' : ℕ), [u, u', z, b, b'].Nodup ∧ (u, z) ∈ A ∧ (z, u') ∈ A ∧ square r u u' b b' ⊆ A

/-- the β piece alone -/
def Base (z : ℕ) (A : Finset (ℕ × ℕ)) (x y : ℕ) : Prop :=
  ∃ u u', [u, u', z].Nodup ∧ A = {(u, z), (z, u')} ∧ ((u = x ∧ u' = y) ∨ (u = y ∧ u' = x))

theorem Lf.mono {z : ℕ} {A A' : Finset (ℕ × ℕ)} (h : Lf z A) (s : A ⊆ A') : Lf z A' := by
  obtain ⟨r, u, u', b, b', n, h1, h2, h3⟩ := h
  exact ⟨r, u, u', b, b', n, s h1, s h2, h3.trans s⟩

theorem FB.leafy {z : ℕ} {k : Bool} {A : Finset (ℕ × ℕ)} {x y : ℕ} (h : FB z k A x y) :
    (k = true → Lf z A) ∧ (k = false → Base z A x y ∨ Lf z A) := by
  induction h with
  | beta h => exact ⟨by simp, fun _ => Or.inl ⟨_, _, h, rfl, Or.inl ⟨rfl, rfl⟩⟩⟩
  | @square s A a a' b b' _ hb hb' hn ih =>
    refine ⟨fun _ => ?_, by simp⟩
    rcases ih.2 rfl with ⟨u, u', n, rfl, hu⟩ | hl
    · have nd : [u, u', z, b, b'].Nodup := by
        simp at n hb hb' ⊢
        omega
      rcases hu with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · refine ⟨s, u, u', b, b', nd, by simp, by simp, ?_⟩
        rw [e1, e2]
        exact Finset.subset_union_right
      · refine ⟨s, u, u', b, b', nd, by simp, by simp, ?_⟩
        rw [e1, e2, square_swap']
        exact Finset.subset_union_right
    · exact hl.mono Finset.subset_union_left
  | join _ _ _ _ ih => exact ⟨by simp, fun _ => Or.inr ((ih.1 rfl).mono Finset.subset_union_left)⟩
  | swap _ ih =>
    refine ⟨ih.1, fun hk => (ih.2 hk).imp (fun ⟨u, u', n, e, hu⟩ => ⟨u, u', n, e, hu.symm⟩) id⟩

/-! ## Small facts -/

theorem pr_sa (r : Bool) (u w : ℕ) : Pr (sa r u w) u w := by
  cases r
  · exact Or.inr rfl
  · exact Or.inl rfl

theorem square_eq_sa (r : Bool) (a a' c c' : ℕ) :
    square r a a' c c' = {sa r a c, sa r a c', sa r a' c, sa r a' c'} := by
  cases r <;> rfl

theorem pr_symm {e : ℕ × ℕ} {a b : ℕ} (h : Pr e a b) : Pr e b a := Or.symm h

theorem pr_nb {S : Finset (ℕ × ℕ)} {e : ℕ × ℕ} {a b : ℕ} (h : Pr e a b) (he : e ∈ S) : Nb S a b := by
  rcases h with rfl | rfl
  · exact Nb.of_mem he
  · exact Nb.of_mem' he

theorem pr_pair {e : ℕ × ℕ} {a b a' b' : ℕ} (h : Pr e a b) (h' : Pr e a' b') :
    (a = a' ∧ b = b') ∨ (a = b' ∧ b = a') := by
  rcases h with rfl | rfl <;> rcases h' with h' | h' <;> simp only [Prod.mk.injEq] at h' <;> omega

theorem pr_unique {B : Finset (ℕ × ℕ)} (o : Oriented B) {e e' : ℕ × ℕ} (he : e ∈ B) (he' : e' ∈ B) {a b : ℕ}
    (h : Pr e a b) (h' : Pr e' a b) : e = e' := by
  rcases h with rfl | rfl <;> rcases h' with rfl | rfl
  · rfl
  · exact absurd he' (o _ _ he)
  · exact absurd he' (o _ _ he)
  · rfl

theorem deg3 {S : Finset (ℕ × ℕ)} (o : Oriented S) {v a b c : ℕ} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : Nb S v a) (hb : Nb S v b) (hc : Nb S v c) : 3 ≤ deg S v := by
  rw [deg_eq_card_nbs o]
  have s : ({a, b, c} : Finset ℕ) ⊆ nbs S v := by
    intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rw [mem_nbs]
    rcases hw with rfl | rfl | rfl
    · exact ha
    · exact hb
    · exact hc
  calc 3 = ({a, b, c} : Finset ℕ).card := (Finset.card_eq_three.2 ⟨a, b, c, hab, hac, hbc, rfl⟩).symm
    _ ≤ _ := Finset.card_le_card s

theorem deg_pair_le {e1 e2 : ℕ × ℕ} (h1 : e1.1 ≠ e1.2) (h2 : e2.1 ≠ e2.2) (v : ℕ) : deg {e1, e2} v ≤ 2 := by
  obtain ⟨a, b⟩ := e1
  obtain ⟨c, d⟩ := e2
  have := deg_insert_le {(c, d)} a b v
  rw [deg_singleton] at this
  simp only at h1 h2
  split_ifs at this <;> omega

theorem sa_ne (r : Bool) {u w : ℕ} (h : u ≠ w) : (sa r u w).1 ≠ (sa r u w).2 := by
  cases r
  · exact h.symm
  · exact h

theorem sa_at (r : Bool) (u w : ℕ) : (sa r u w).1 = w ∨ (sa r u w).2 = w := by
  cases r
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem Cub.cut_two {B : Finset (ℕ × ℕ)} (c : Cub B) {X : Finset ℕ} (hX : X ⊆ supp B) {v w : ℕ} (hv : v ∈ X)
    (hw : w ∈ supp B) (hw' : w ∉ X) {e1 e2 : ℕ × ℕ} (h : ∀ e ∈ cut B X, e = e1 ∨ e = e2) : False := by
  have sub : cut B X ⊆ {e1, e2} := fun e he => by
    rcases h e he with rfl | rfl
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have t := c.three X hX ⟨v, hv⟩ (fun e => hw' (by rw [e]; exact hw))
  have := (Finset.card_le_card sub).trans (Finset.card_insert_le _ _)
  rw [Finset.card_singleton] at this
  omega

/-- the third arc at a vertex with two known arcs -/
theorem third_arc {B : Finset (ℕ × ℕ)} (c : Cub B) {e1 e2 : ℕ × ℕ} (h1 : e1 ∈ B) (h2 : e2 ∈ B) {v : ℕ}
    (a1 : e1.1 = v ∨ e1.2 = v) :
    ∃ e ∈ B, e ∉ ({e1, e2} : Finset (ℕ × ℕ)) ∧ ∃ w, Pr e w v := by
  have vB : v ∈ supp B := by
    rcases a1 with rfl | rfl
    · exact fst_mem_supp h1
    · exact snd_mem_supp h1
  have sub : ({e1, e2} : Finset (ℕ × ℕ)) ⊆ B := by
    intro e he
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl
    · exact h1
    · exact h2
  have lt : deg {e1, e2} v < deg B v := by
    rw [c.cubic v vB]
    have := deg_pair_le (c.noloop h1) (c.noloop h2) v
    omega
  obtain ⟨e, he, hS, hv⟩ := deg_lt_exists sub lt
  refine ⟨e, he, hS, ?_⟩
  rcases hv with h | h
  · exact ⟨e.2, Or.inr (Prod.ext h rfl)⟩
  · exact ⟨e.1, Or.inl (Prod.ext rfl h)⟩

/-! ## The leaf of a necklace -/

set_option maxHeartbeats 1000000 in
theorem neck_leaf {B : Finset (ℕ × ℕ)} (c : Cub B) (hn : Necklace B) :
    ∃ h k : ℕ, ∃ p y : ℕ → ℕ, LeafIn B h k p y := by
  obtain ⟨P, Q, x, y, z, z', hP, hQ, d, hB⟩ := hn
  have QB : Q ⊆ B := by
    rcases hB with rfl | rfl <;> exact Finset.subset_union_right.trans Finset.subset_union_left
  obtain ⟨ezz, hezz, pzz⟩ : ∃ e ∈ B, Pr e z' z := by
    rcases hB with rfl | rfl
    · exact ⟨(z, z'), by simp, Or.inr rfl⟩
    · exact ⟨(z', z), by simp, Or.inl rfl⟩
  have zQ : z ∉ supp Q := hP.not_other d
  obtain ⟨r, u, u', b, b', nd, a1, a2, sq⟩ := hQ.leafy.1 rfl
  have n10 : u ≠ u' ∧ u ≠ z' ∧ u ≠ b ∧ u ≠ b' ∧ u' ≠ z' ∧ u' ≠ b ∧ u' ≠ b' ∧ z' ≠ b ∧ z' ≠ b' ∧ b ≠ b' := by
    simp at nd
    omega
  obtain ⟨uu, uz, ub, ub', u'z, u'b, u'b', zb, zb', bb⟩ := n10
  have mQ : ∀ v, (v = u ∨ v = u' ∨ v = z' ∨ v = b ∨ v = b') → v ∈ supp Q := by
    intro v hv
    have sb : b ∈ supp Q := supp_mono sq (by rw [supp_sq]; simp)
    have sb' : b' ∈ supp Q := supp_mono sq (by rw [supp_sq]; simp)
    rcases hv with rfl | rfl | rfl | rfl | rfl
    · exact left_mem_supp a1
    · exact right_mem_supp a2
    · exact right_mem_supp a1
    · exact sb
    · exact sb'
  have zu : z ≠ u := fun e => zQ (mQ z (Or.inl e))
  have zu' : z ≠ u' := fun e => zQ (mQ z (Or.inr (Or.inl e)))
  have zz : z ≠ z' := fun e => zQ (mQ z (Or.inr (Or.inr (Or.inl e))))
  have zb2 : z ≠ b := fun e => zQ (mQ z (Or.inr (Or.inr (Or.inr (Or.inl e)))))
  have zb2' : z ≠ b' := fun e => zQ (mQ z (Or.inr (Or.inr (Or.inr (Or.inr e)))))
  have q1 : (u, z') ∈ B := QB a1
  have q2 : (z', u') ∈ B := QB a2
  have s1 : sa r u b ∈ B := QB (sq (by rw [square_eq_sa]; simp))
  have s2 : sa r u b' ∈ B := QB (sq (by rw [square_eq_sa]; simp))
  have s3 : sa r u' b ∈ B := QB (sq (by rw [square_eq_sa]; simp))
  have s4 : sa r u' b' ∈ B := QB (sq (by rw [square_eq_sa]; simp))
  -- the third arcs at b and b'
  obtain ⟨eb, heb, nb, wb, pb⟩ := third_arc c s1 s3 (sa_at r u b)
  obtain ⟨eb', heb', nb', wb', pb'⟩ := third_arc c s2 s4 (sa_at r u b')
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at nb nb'
  have o := c.ori
  have wbb : wb ≠ b := by
    have := c.noloop heb
    rcases pb with rfl | rfl
    · exact this
    · exact fun e => this e.symm
  have wbb' : wb' ≠ b' := by
    have := c.noloop heb'
    rcases pb' with rfl | rfl
    · exact this
    · exact fun e => this e.symm
  have wbu : wb ≠ u := by
    rintro rfl; exact nb.1 (pr_unique o heb s1 pb (pr_sa r _ b))
  have wbu' : wb ≠ u' := by
    rintro rfl; exact nb.2 (pr_unique o heb s3 pb (pr_sa r _ b))
  have wb'u : wb' ≠ u := by
    rintro rfl; exact nb'.1 (pr_unique o heb' s2 pb' (pr_sa r _ b'))
  have wb'u' : wb' ≠ u' := by
    rintro rfl; exact nb'.2 (pr_unique o heb' s4 pb' (pr_sa r _ b'))
  -- the arcs at z'
  let Sz : Finset (ℕ × ℕ) := {(u, z'), (z', u'), ezz}
  have SzB : Sz ⊆ B := by
    intro e he
    simp only [Sz, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl
    · exact q1
    · exact q2
    · exact hezz
  have dz : 3 ≤ deg Sz z' := deg3 (o.mono SzB) uu zu.symm zu'.symm (Nb.of_mem' (by simp [Sz]))
    (Nb.of_mem (by simp [Sz])) (pr_nb pzz (by simp [Sz]))
  have atz : ∀ e ∈ B, (e.1 = z' ∨ e.2 = z') → e = (u, z') ∨ e = (z', u') ∨ e = ezz := by
    intro e he hz
    by_contra k
    have k' : e ∉ Sz := by simpa [Sz] using k
    exact full_vertex c SzB he k' hz dz
  have wbz : wb ≠ z' := by
    rintro rfl
    have at' : eb.1 = wb ∨ eb.2 = wb := by rcases pb with rfl | rfl <;> simp
    rcases atz eb heb at' with e | e | e
    · rcases pr_pair pb (Or.inl e) with ⟨-, h⟩ | ⟨-, h⟩ <;> omega
    · rcases pr_pair pb (Or.inr e) with ⟨-, h⟩ | ⟨-, h⟩ <;> omega
    · rw [e] at pb; rcases pr_pair pb pzz with ⟨-, h⟩ | ⟨-, h⟩ <;> omega
  have wb'z : wb' ≠ z' := by
    rintro rfl
    have at' : eb'.1 = wb' ∨ eb'.2 = wb' := by rcases pb' with rfl | rfl <;> simp
    rcases atz eb' heb' at' with e | e | e
    · rcases pr_pair pb' (Or.inl e) with ⟨-, h⟩ | ⟨-, h⟩ <;> omega
    · rcases pr_pair pb' (Or.inr e) with ⟨-, h⟩ | ⟨-, h⟩ <;> omega
    · rw [e] at pb'; rcases pr_pair pb' pzz with ⟨-, h⟩ | ⟨-, h⟩ <;> omega
  -- the nine arcs of the leaf, and all arcs at its inner vertices
  let Ls : Finset (ℕ × ℕ) := {(u, z'), (z', u'), ezz, sa r u b, sa r u' b, eb, sa r u b', sa r u' b', eb'}
  have LsB : Ls ⊆ B := by
    intro e he
    simp only [Ls, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact q1
    · exact q2
    · exact hezz
    · exact s1
    · exact s3
    · exact heb
    · exact s2
    · exact s4
    · exact heb'
  have oL : Oriented Ls := o.mono LsB
  have full : ∀ e ∈ B, ∀ v, (v = u ∨ v = u' ∨ v = z' ∨ v = b ∨ v = b') → (e.1 = v ∨ e.2 = v) → e ∈ Ls := by
    intro e he v hv hev
    by_contra hS
    refine full_vertex c LsB he hS hev ?_
    rcases hv with h | h | h | h | h <;> subst v
    · exact deg3 oL zb zb' bb (Nb.of_mem (by simp [Ls])) (pr_nb (pr_sa r _ b) (by simp [Ls]))
        (pr_nb (pr_sa r _ b') (by simp [Ls]))
    · exact deg3 oL zb zb' bb (Nb.of_mem' (by simp [Ls])) (pr_nb (pr_sa r _ b) (by simp [Ls]))
        (pr_nb (pr_sa r _ b') (by simp [Ls]))
    · exact deg3 oL uu zu.symm zu'.symm (Nb.of_mem' (by simp [Ls])) (Nb.of_mem (by simp [Ls]))
        (pr_nb pzz (by simp [Ls]))
    · exact deg3 oL uu wbu.symm wbu'.symm (pr_nb (pr_sa r u _) (by simp [Ls])).symm
        (pr_nb (pr_sa r u' _) (by simp [Ls])).symm (pr_nb pb (by simp [Ls])).symm
    · exact deg3 oL uu wb'u.symm wb'u'.symm (pr_nb (pr_sa r u _) (by simp [Ls])).symm
        (pr_nb (pr_sa r u' _) (by simp [Ls])).symm (pr_nb pb' (by simp [Ls])).symm
  -- the cut of the five inner vertices
  let X : Finset ℕ := {u, u', z', b, b'}
  have bB : b ∈ supp B := (pr_nb (pr_sa r u b) s1).right_mem
  have bB' : b' ∈ supp B := (pr_nb (pr_sa r u b') s2).right_mem
  have XB : X ⊆ supp B := by
    intro v hv
    simp only [X, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl
    · exact left_mem_supp q1
    · exact right_mem_supp q2
    · exact right_mem_supp q1
    · exact bB
    · exact bB'
  have zB : z ∈ supp B := (pr_nb pzz hezz).right_mem
  have zX : z ∉ X := by
    simp only [X, Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨zu, zu', zz, zb2, zb2'⟩
  have uX : u ∈ X := by simp [X]
  have inX : ∀ e ∈ cut B X, e ∈ B ∧ ¬(e.1 ∈ X ↔ e.2 ∈ X) ∧
      ∃ v, (v = u ∨ v = u' ∨ v = z' ∨ v = b ∨ v = b') ∧ (e.1 = v ∨ e.2 = v) := by
    intro e he
    obtain ⟨heB, hx⟩ := mem_cut.1 he
    refine ⟨heB, hx, ?_⟩
    by_cases h1 : e.1 ∈ X
    · simp only [X, Finset.mem_insert, Finset.mem_singleton] at h1
      exact ⟨e.1, h1, Or.inl rfl⟩
    · have h2 : e.2 ∈ X := by
        by_contra h2
        exact hx (iff_of_false h1 h2)
      simp only [X, Finset.mem_insert, Finset.mem_singleton] at h2
      exact ⟨e.2, h2, Or.inr rfl⟩
  have pin : ∀ {e : ℕ × ℕ} {a a' : ℕ}, Pr e a a' → a ∈ X → a' ∈ X → (e.1 ∈ X ↔ e.2 ∈ X) := by
    intro e a a' h ha ha'
    rcases h with rfl | rfl
    · exact iff_of_true ha ha'
    · exact iff_of_true ha' ha
  have wbb'' : wb ≠ b' := by
    intro hw
    refine c.cut_two XB uX zB zX (e1 := ezz) (e2 := eb') (fun e he => ?_)
    obtain ⟨heB, hx, v, hv, hev⟩ := inX e he
    have eL := full e heB v hv hev
    simp only [Ls, Finset.mem_insert, Finset.mem_singleton] at eL
    rcases eL with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd (pin (Or.inl rfl : Pr (u, z') u z') (by simp [X]) (by simp [X])) hx
    · exact absurd (pin (Or.inl rfl : Pr (z', u') z' u') (by simp [X]) (by simp [X])) hx
    · exact Or.inl rfl
    · exact absurd (pin (pr_sa r u b) (by simp [X]) (by simp [X])) hx
    · exact absurd (pin (pr_sa r u' b) (by simp [X]) (by simp [X])) hx
    · exact absurd (pin pb (by simp [X, hw]) (by simp [X])) hx
    · exact absurd (pin (pr_sa r u b') (by simp [X]) (by simp [X])) hx
    · exact absurd (pin (pr_sa r u' b') (by simp [X]) (by simp [X])) hx
    · exact Or.inr rfl
  have wb'b : wb' ≠ b := by
    intro hw
    refine c.cut_two XB uX zB zX (e1 := ezz) (e2 := eb) (fun e he => ?_)
    obtain ⟨heB, hx, v, hv, hev⟩ := inX e he
    have eL := full e heB v hv hev
    simp only [Ls, Finset.mem_insert, Finset.mem_singleton] at eL
    rcases eL with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd (pin (Or.inl rfl : Pr (u, z') u z') (by simp [X]) (by simp [X])) hx
    · exact absurd (pin (Or.inl rfl : Pr (z', u') z' u') (by simp [X]) (by simp [X])) hx
    · exact Or.inl rfl
    · exact absurd (pin (pr_sa r u b) (by simp [X]) (by simp [X])) hx
    · exact absurd (pin (pr_sa r u' b) (by simp [X]) (by simp [X])) hx
    · exact Or.inr rfl
    · exact absurd (pin (pr_sa r u b') (by simp [X]) (by simp [X])) hx
    · exact absurd (pin (pr_sa r u' b') (by simp [X]) (by simp [X])) hx
    · exact absurd (pin pb' (by simp [X, hw]) (by simp [X])) hx
  -- the leaf
  refine ⟨u, u', fun i => if i = 0 then z' else if i = 1 then b else b',
    fun i => if i = 0 then z else if i = 1 then wb else wb', ?_⟩
  refine { hk := uu, ph := ?_, pinj := ?_, yo := ?_, adj := ?_, only := ?_ }
  · intro i hi
    interval_cases i
    · exact ⟨uz.symm, u'z.symm⟩
    · exact ⟨ub.symm, u'b.symm⟩
    · exact ⟨ub'.symm, u'b'.symm⟩
  · intro i hi i' hi' e
    interval_cases i <;> interval_cases i'
    · rfl
    · exact absurd e zb
    · exact absurd e zb'
    · exact absurd e.symm zb
    · rfl
    · exact absurd e bb
    · exact absurd e.symm zb'
    · exact absurd e.symm bb
    · rfl
  · intro i hi
    interval_cases i
    · refine ⟨zu, zu', fun i' hi' => ?_⟩
      interval_cases i'
      · exact zz
      · exact zb2
      · exact zb2'
    · refine ⟨wbu, wbu', fun i' hi' => ?_⟩
      interval_cases i'
      · exact wbz
      · exact wbb
      · exact wbb''
    · refine ⟨wb'u, wb'u', fun i' hi' => ?_⟩
      interval_cases i'
      · exact wb'z
      · exact wb'b
      · exact wbb'
  · intro i hi j hj
    interval_cases i <;> interval_cases j
    · exact ⟨(u, z'), q1, Or.inl rfl⟩
    · exact ⟨(z', u'), q2, Or.inr rfl⟩
    · exact ⟨ezz, hezz, pr_symm pzz⟩
    · exact ⟨_, s1, pr_sa r u b⟩
    · exact ⟨_, s3, pr_sa r u' b⟩
    · exact ⟨eb, heb, pb⟩
    · exact ⟨_, s2, pr_sa r u b'⟩
    · exact ⟨_, s4, pr_sa r u' b'⟩
    · exact ⟨eb', heb', pb'⟩
  · intro e he hin
    have conv : ∀ v, InL u u' (fun i => if i = 0 then z' else if i = 1 then b else b') v →
        (v = u ∨ v = u' ∨ v = z' ∨ v = b ∨ v = b') := by
      rintro v (h | h | ⟨i, hi, h⟩)
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · interval_cases i
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
    obtain ⟨v, hv, hev⟩ : ∃ v, (v = u ∨ v = u' ∨ v = z' ∨ v = b ∨ v = b') ∧ (e.1 = v ∨ e.2 = v) := by
      rcases hin with h | h
      · exact ⟨e.1, conv _ h, Or.inl rfl⟩
      · exact ⟨e.2, conv _ h, Or.inr rfl⟩
    have eL := full e he v hv hev
    simp only [Ls, Finset.mem_insert, Finset.mem_singleton] at eL
    rcases eL with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨0, by norm_num, 0, by norm_num, Or.inl rfl⟩
    · exact ⟨0, by norm_num, 1, by norm_num, Or.inr rfl⟩
    · exact ⟨0, by norm_num, 2, by norm_num, pr_symm pzz⟩
    · exact ⟨1, by norm_num, 0, by norm_num, pr_sa r u b⟩
    · exact ⟨1, by norm_num, 1, by norm_num, pr_sa r u' b⟩
    · exact ⟨1, by norm_num, 2, by norm_num, pb⟩
    · exact ⟨2, by norm_num, 0, by norm_num, pr_sa r u b'⟩
    · exact ⟨2, by norm_num, 1, by norm_num, pr_sa r u' b'⟩
    · exact ⟨2, by norm_num, 2, by norm_num, pb'⟩

/-- the case of a necklace -/
theorem mixedNeck : MixedNeck := by
  intro A L _ hn
  obtain ⟨h, k, p, y, Lf⟩ := neck_leaf L.mixMin.cub hn
  exact L.mixMin.no_leaf Lf

/-- the step with vertices of degree two -/
theorem mixedStep : MixedStep := mixedStep_of mixedFN mixedNeck

end Seven.Obst
