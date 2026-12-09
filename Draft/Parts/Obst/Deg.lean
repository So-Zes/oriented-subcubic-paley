module

public import Draft.Parts.Obst.Pivot

@[expose] public section

/-!
# Degrees in chains

`Low k A x y w`: no loops; for k = true the ends are not adjacent; every vertex other than the ends and the
β vertex `w` has degree at least three; the ends have degree at least two (k = true) or one (k = false).

* `FN.low`, `FB.low`: the invariant.
* `chain_beta`: in a chain `A ∪ B` a vertex of degree at most two is the β vertex of one of the two parts.
-/
namespace Seven.Obst
open Seven

variable {V : Type*} [DecidableEq V]

/-- side goals on small explicit arc sets -/
macro "obst_side" : tactic => `(tactic| first | (simp; tauto) | simp_all | tauto)

omit [DecidableEq V] in
theorem nodup4 {x y s t : V} (h : [x, y, s, t].Nodup) :
    x ≠ y ∧ x ≠ s ∧ x ≠ t ∧ y ≠ s ∧ y ≠ t ∧ s ≠ t := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro e <;> subst e <;> simp at h

structure Low (k : Bool) (A : Finset (V × V)) (x y : V) (w : Option V) : Prop where
  ne : x ≠ y
  noloop : ∀ e ∈ A, e.1 ≠ e.2
  nonadj : k = true → ¬ Nb A x y
  inner : ∀ v ∈ supp A, v ≠ x → v ≠ y → w ≠ some v → 3 ≤ deg A v
  left : (if k then 2 else 1) ≤ deg A x
  right : (if k then 2 else 1) ≤ deg A y

theorem Low.swap {k A} {x y : V} {w} (h : Low k A x y w) : Low k A y x w :=
  ⟨h.ne.symm, h.noloop, fun hk n => h.nonadj hk n.symm, fun v hv a b c => h.inner v hv b a c, h.right, h.left⟩

theorem Low.mem_left {k A} {x y : V} {w} (h : Low k A x y w) : x ∈ supp A := by
  have := h.left; rw [← deg_pos]; split at this <;> omega
theorem Low.mem_right {k A} {x y : V} {w} (h : Low k A x y w) : y ∈ supp A := h.swap.mem_left

theorem deg_two {a b c : V} (h : b ≠ c) (B : Finset (V × V)) (s : {(a, b), (a, c)} ⊆ B) : 2 ≤ deg B a := by
  refine le_trans ?_ (deg_mono s a)
  rw [deg_insert (by simp [h]), deg_singleton]; split_ifs <;> first | omega | simp_all

theorem deg_two' {a b c : V} (h : b ≠ c) (B : Finset (V × V)) (s : {(b, a), (c, a)} ⊆ B) : 2 ≤ deg B a := by
  refine le_trans ?_ (deg_mono s a)
  rw [deg_insert (by simp [h]), deg_singleton]; split_ifs <;> first | omega | simp_all

theorem deg_one {a b : V} (B : Finset (V × V)) (s : (a, b) ∈ B ∨ (b, a) ∈ B) : 1 ≤ deg B a := by
  have : a ∈ supp B := by rcases s with s | s; exact left_mem_supp s; exact right_mem_supp s
  rw [← deg_pos] at this; omega

theorem low_alpha {x y : V} (h : x ≠ y) : Low false {(x, y)} x y none :=
  ⟨h, by simp [h], by simp, fun v hv a b _ => by simp at hv; tauto, deg_one (b := y) _ (by simp), deg_one (b := x) _ (by simp)⟩

theorem low_beta {x y z : V} (h : [x, y, z].Nodup) : Low false {(x, z), (z, y)} x y (some z) := by
  obtain ⟨h1, h2, h3⟩ := nodup3 h
  refine ⟨h1, ?_, by simp, fun v hv a b c => ?_, deg_one (b := z) _ (by simp), deg_one (b := z) _ (by simp)⟩
  · intro e he
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl
    · exact h2
    · exact Ne.symm h3
  · have hz : v = z := by simp at hv; tauto
    exact absurd (congrArg some hz.symm) c

theorem low_gamma {x y s t : V} (h : [x, y, s, t].Nodup) :
    Low true {(s, x), (s, y), (x, t), (y, t), (s, t)} x y none := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := nodup4 h
  refine ⟨h1, ?_, fun _ n => ?_, fun v hv a b _ => ?_, ?_, ?_⟩
  · intro e he
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl | rfl
    · exact Ne.symm h2
    · exact Ne.symm h4
    · exact h3
    · exact h5
    · exact h6
  · simp [Nb] at n; tauto
  · have hv' : v = s ∨ v = t := by simp at hv; tauto
    rcases hv' with e | e <;> rw [e]
    · refine le_trans ?_ (deg_mono (A := {(s, x), (s, y), (s, t)}) (by intro e; simp; tauto) s)
      rw [deg_insert (by obst_side), deg_insert (by obst_side), deg_singleton]
      split_ifs <;> first | omega | simp_all
    · refine le_trans ?_ (deg_mono (A := {(x, t), (y, t), (s, t)}) (by intro e; simp; tauto) t)
      rw [deg_insert (by obst_side), deg_insert (by obst_side), deg_singleton]
      split_ifs <;> first | omega | simp_all
  · show 2 ≤ deg _ x
    refine le_trans ?_ (deg_mono (A := {(s, x), (x, t)}) (by intro e; simp; tauto) x)
    rw [deg_insert (by obst_side), deg_singleton]
    split_ifs <;> first | omega | simp_all
  · show 2 ≤ deg _ y
    refine le_trans ?_ (deg_mono (A := {(s, y), (y, t)}) (by intro e; simp; tauto) y)
    rw [deg_insert (by obst_side), deg_singleton]
    split_ifs <;> first | omega | simp_all

theorem low_square {A : Finset (V × V)} {a a' b b' : V} {w} (s : Bool) (h : Low false A a a' w)
    (hb : b ∉ supp A) (hb' : b' ∉ supp A) (hn : b ≠ b') :
    Low true (A ∪ square s a a' b b') b b' w := by
  have ha := h.mem_left
  have ha' := h.mem_right
  have nab : a ≠ b := fun e => hb (e ▸ ha)
  have nab' : a ≠ b' := fun e => hb' (e ▸ ha)
  have na'b : a' ≠ b := fun e => hb (e ▸ ha')
  have na'b' : a' ≠ b' := fun e => hb' (e ▸ ha')
  have dis : Disjoint A (square s a a' b b') := by
    rw [Finset.disjoint_left]
    intro e he m
    have h1 := fst_mem_supp he
    have h2 := snd_mem_supp he
    cases s <;> simp [square] at m <;> rcases m with rfl | rfl | rfl | rfl <;> simp_all
  have dsq : ∀ v, v = a ∨ v = a' ∨ v = b ∨ v = b' → 2 ≤ deg (square s a a' b b') v := by
    rintro v (rfl | rfl | rfl | rfl) <;> cases s
    · exact deg_two' hn _ (by intro e; simp [square]; tauto)
    · exact deg_two hn _ (by intro e; simp [square]; tauto)
    · exact deg_two' hn _ (by intro e; simp [square]; tauto)
    · exact deg_two hn _ (by intro e; simp [square]; tauto)
    · exact deg_two (b := a) (c := a') h.ne _ (by intro e; simp [square]; tauto)
    · exact deg_two' (b := a) (c := a') h.ne _ (by intro e; simp [square]; tauto)
    · exact deg_two (b := a) (c := a') h.ne _ (by intro e; simp [square]; tauto)
    · exact deg_two' (b := a) (c := a') h.ne _ (by intro e; simp [square]; tauto)
  refine ⟨hn, ?_, fun _ n => ?_, fun v hv x y z => ?_, ?_, ?_⟩
  · intro e he
    rcases Finset.mem_union.1 he with he | he
    · exact h.noloop e he
    · cases s <;> simp [square] at he <;> rcases he with rfl | rfl | rfl | rfl <;> simp_all [Ne.symm]
  · rcases nb_union.1 n with n | n
    · exact hb n.left_mem
    · cases s <;> simp [Nb, square] at n <;> tauto
  · rw [deg_union dis]
    by_cases hv' : v = a ∨ v = a'
    · have := dsq v (by tauto)
      have : 1 ≤ deg A v := by rcases hv' with rfl | rfl; exact (by simpa using h.left); exact (by simpa using h.right)
      omega
    · have m : v ∈ supp A := by
        rcases Finset.mem_union.1 (by rwa [supp_union] at hv : v ∈ supp A ∪ supp (square s a a' b b')) with m | m
        · exact m
        · rw [supp_sq] at m; simp at m; tauto
      have := h.inner v m (by tauto) (by tauto) z
      omega
  · simp only [ite_true]; rw [deg_union dis]; have := dsq b (by tauto); omega
  · simp only [ite_true]; rw [deg_union dis]; have := dsq b' (by tauto); omega

theorem low_join {A : Finset (V × V)} {x x' y y' : V} {w} (h : Low true A x x' w)
    (hy : y ∉ supp A) (hy' : y' ∉ supp A) (hn : y ≠ y') :
    Low false (A ∪ {(x, y), (y', x')}) y y' w := by
  have hx := h.mem_left
  have hx' := h.mem_right
  have dis : Disjoint A {(x, y), (y', x')} := by
    rw [Finset.disjoint_left]
    intro e he m
    simp at m
    rcases m with rfl | rfl
    · exact hy (snd_mem_supp he)
    · exact hy' (fst_mem_supp he)
  refine ⟨hn, ?_, by simp, fun v hv a b c => ?_, deg_one _ (b := x) (by simp), deg_one _ (b := x') (by simp)⟩
  · intro e he
    rcases Finset.mem_union.1 he with he | he
    · exact h.noloop e he
    · simp at he; rcases he with rfl | rfl
      · exact fun e => hy (by rw [← show x = y from e]; exact hx)
      · exact fun e => hy' (by rw [show y' = x' from e]; exact hx')
  · rw [deg_union dis]
    have l := h.left
    have r := h.right
    simp only [ite_true] at l r
    simp only [supp_union, supp_insert, supp_singleton, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton] at hv
    by_cases ex : v = x
    · rw [ex]; have := deg_one (a := x) (b := y) {(x, y), (y', x')} (by simp); omega
    by_cases ex' : v = x'
    · rw [ex']; have := deg_one (a := x') (b := y') {(x, y), (y', x')} (by simp); omega
    have m : v ∈ supp A := by tauto
    have := h.inner v m ex ex' c; omega

theorem FN.low {k A} {x y : V} (h : FN k A x y) : Low k A x y none := by
  induction h with
  | alpha h => exact low_alpha h
  | gamma h => exact low_gamma h
  | square s _ hb hb' hn ih => exact low_square s ih hb hb' hn
  | join _ hy hy' hn ih => exact low_join ih hy hy' hn
  | swap _ ih => exact ih.swap

theorem FB.low {z : V} {k A x y} (h : FB z k A x y) : Low k A x y (some z) := by
  induction h with
  | beta h => exact low_beta h
  | square s _ hb hb' hn ih => exact low_square s ih hb hb' hn
  | join _ hy hy' hn ih => exact low_join ih hy hy' hn
  | swap _ ih => exact ih.swap

theorem forces_low {k A} {x y : V} (h : Forces k A x y) : ∃ w, Low k A x y w := by
  rcases forces_cases h with h | ⟨z, h⟩
  · exact ⟨_, h.low⟩
  · exact ⟨_, h.low⟩

/-- the two parts of a chain have no common arc -/
theorem chain_disjoint {A B : Finset (V × V)} {x y : V} {w w'} (hA : Low false A x y w) (hB : Low true B x y w')
    (d : supp A ∩ supp B = {x, y}) : Disjoint A B := by
  rw [Finset.disjoint_left]
  intro e he m
  have h1 : e.1 ∈ supp A ∩ supp B := Finset.mem_inter.2 ⟨fst_mem_supp he, fst_mem_supp m⟩
  have h2 : e.2 ∈ supp A ∩ supp B := Finset.mem_inter.2 ⟨snd_mem_supp he, snd_mem_supp m⟩
  rw [d] at h1 h2
  simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
  have ne := hA.noloop e he
  apply hB.nonadj rfl
  obtain ⟨a, b⟩ := e
  simp only at h1 h2 ne
  rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
  · exact absurd rfl ne
  · exact Or.inl m
  · exact Or.inr m
  · exact absurd rfl ne

/-- a vertex of a chain with degree at most two is the β vertex of one of the parts -/
theorem chain_beta {A B : Finset (V × V)} {x y v : V} (hA : Forces false A x y) (hB : Forces true B x y)
    (d : supp A ∩ supp B = {x, y}) (hv : v ∈ supp (A ∪ B)) (h2 : deg (A ∪ B) v ≤ 2) :
    FB v false A x y ∨ FB v true B x y := by
  rcases forces_cases hA with a | ⟨z, a⟩ <;> rcases forces_cases hB with b | ⟨z', b⟩
  all_goals first
    | (have la := a.low; have lb := b.low
       have dis := chain_disjoint la lb d
       rw [deg_union dis] at h2
       have ends : v ≠ x ∧ v ≠ y := by
         constructor <;> rintro rfl
         · have := la.left; have := lb.left; simp at *; omega
         · have := la.right; have := lb.right; simp at *; omega
       rcases Finset.mem_union.1 (by rwa [supp_union] at hv : v ∈ supp A ∪ supp B) with m | m
       · first
         | (by_cases e : some v = some z
            · left; simp only [Option.some.injEq] at e; subst e; exact a
            · have := la.inner v m ends.1 ends.2 (fun k => e k.symm); omega)
         | (have := la.inner v m ends.1 ends.2 (by simp); omega)
       · first
         | (by_cases e : some v = some z'
            · right; simp only [Option.some.injEq] at e; subst e; exact b
            · have := lb.inner v m ends.1 ends.2 (fun k => e k.symm); omega)
         | (have := lb.inner v m ends.1 ends.2 (by simp); omega))

end Seven.Obst
