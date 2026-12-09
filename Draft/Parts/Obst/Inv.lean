module

public import Draft.Parts.Obst.Deg

@[expose] public section

/-!
# Inversion of chains

The last constructor of a chain, up to the order of its two ends.

* `FN.inv`: a chain without β end with equal labels is a γ-piece or a square on a chain with different labels;
  with different labels it is one arc or a join of a chain with equal labels.
* `FB.inv`: the same for chains with a β end (the β end itself instead of the arc).
* `FB.deg_mid`: the β vertex has degree two.
-/
namespace Seven.Obst
open Seven

variable {V : Type*} [DecidableEq V]

def GammaSet (x y s t : V) : Finset (V × V) := {(s, x), (s, y), (x, t), (y, t), (s, t)}

theorem gammaSet_swap (x y s t : V) : GammaSet y x s t = GammaSet x y s t := by
  ext; simp [GammaSet]; tauto

theorem square_swap (s : Bool) (a a' b b' : V) : square s a a' b' b = square s a a' b b' := by
  cases s <;> ext <;> simp [square] <;> tauto

theorem square_swap' (s : Bool) (a a' b b' : V) : square s a' a b b' = square s a a' b b' := by
  cases s <;> ext <;> simp [square] <;> tauto

/-- equal labels, no β end: the last constructor -/
def NTrue (A : Finset (V × V)) (x y : V) : Prop :=
  (∃ s t, [x, y, s, t].Nodup ∧ A = GammaSet x y s t) ∨
  ∃ (r : Bool) (C : Finset (V × V)) (a a' : V), FN false C a a' ∧ x ∉ supp C ∧ y ∉ supp C ∧ x ≠ y ∧
    A = C ∪ square r a a' x y

/-- different labels, no β end: the last constructor -/
def NFalse (A : Finset (V × V)) (x y : V) : Prop :=
  (x ≠ y ∧ (A = {(x, y)} ∨ A = {(y, x)})) ∨
  ∃ (C : Finset (V × V)) (c c' : V), FN true C c c' ∧ x ∉ supp C ∧ y ∉ supp C ∧ x ≠ y ∧
    (A = C ∪ {(c, x), (y, c')} ∨ A = C ∪ {(c, y), (x, c')})

theorem NTrue.swap {A : Finset (V × V)} {x y : V} (h : NTrue A x y) : NTrue A y x := by
  rcases h with ⟨s, t, n, rfl⟩ | ⟨r, C, a, a', h, hx, hy, ne, rfl⟩
  · left; refine ⟨s, t, ?_, (gammaSet_swap x y s t).symm⟩
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, not_or] at n ⊢; tauto
  · right; exact ⟨r, C, a, a', h, hy, hx, ne.symm, by rw [square_swap]⟩

theorem NFalse.swap {A : Finset (V × V)} {x y : V} (h : NFalse A x y) : NFalse A y x := by
  rcases h with ⟨ne, h⟩ | ⟨C, c, c', h, hx, hy, ne, e⟩
  · exact Or.inl ⟨ne.symm, h.symm⟩
  · right; refine ⟨C, c, c', h, hy, hx, ne.symm, e.symm⟩

theorem FN.inv {k A} {x y : V} (h : FN k A x y) : (k = true → NTrue A x y) ∧ (k = false → NFalse A x y) := by
  induction h with
  | alpha h => exact ⟨by simp, fun _ => Or.inl ⟨h, Or.inl rfl⟩⟩
  | gamma h => exact ⟨fun _ => Or.inl ⟨_, _, h, rfl⟩, by simp⟩
  | square s hA hb hb' hn _ => exact ⟨fun _ => Or.inr ⟨s, _, _, _, hA, hb, hb', hn, rfl⟩, by simp⟩
  | join hA hy hy' hn _ => exact ⟨by simp, fun _ => Or.inr ⟨_, _, _, hA, hy, hy', hn, Or.inl rfl⟩⟩
  | swap _ ih => exact ⟨fun k => (ih.1 k).swap, fun k => (ih.2 k).swap⟩

/-- equal labels, β end z: the last constructor -/
def BTrue (z : V) (A : Finset (V × V)) (x y : V) : Prop :=
  ∃ (r : Bool) (C : Finset (V × V)) (a a' : V), FB z false C a a' ∧ x ∉ supp C ∧ y ∉ supp C ∧ x ≠ y ∧
    A = C ∪ square r a a' x y

/-- different labels, β end z: the last constructor -/
def BFalse (z : V) (A : Finset (V × V)) (x y : V) : Prop :=
  ([x, y, z].Nodup ∧ (A = {(x, z), (z, y)} ∨ A = {(y, z), (z, x)})) ∨
  ∃ (C : Finset (V × V)) (c c' : V), FB z true C c c' ∧ x ∉ supp C ∧ y ∉ supp C ∧ x ≠ y ∧
    (A = C ∪ {(c, x), (y, c')} ∨ A = C ∪ {(c, y), (x, c')})

theorem FB.inv {z : V} {k A x y} (h : FB z k A x y) : (k = true → BTrue z A x y) ∧ (k = false → BFalse z A x y) := by
  induction h with
  | beta h => exact ⟨by simp, fun _ => Or.inl ⟨h, Or.inl rfl⟩⟩
  | square s hA hb hb' hn _ => exact ⟨fun _ => ⟨s, _, _, _, hA, hb, hb', hn, rfl⟩, by simp⟩
  | join hA hy hy' hn _ => exact ⟨by simp, fun _ => Or.inr ⟨_, _, _, hA, hy, hy', hn, Or.inl rfl⟩⟩
  | swap _ ih =>
    refine ⟨fun k => ?_, fun k => ?_⟩
    · obtain ⟨r, C, a, a', h, hx, hy, ne, e⟩ := ih.1 k
      exact ⟨r, C, a, a', h, hy, hx, ne.symm, by rw [e, square_swap]⟩
    · rcases ih.2 k with ⟨n, e⟩ | ⟨C, c, c', h, hx, hy, ne, e⟩
      · left; refine ⟨?_, e.symm⟩
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, not_or] at n ⊢; tauto
      · right; exact ⟨C, c, c', h, hy, hx, ne.symm, e.symm⟩

/-- the β vertex has degree two -/
theorem FB.deg_mid {z : V} {k A x y} (h : FB z k A x y) : deg A z = 2 := by
  induction h with
  | @beta x y h =>
    obtain ⟨_, h2, h3⟩ := nodup3 h
    rw [deg_insert (by simp; tauto), deg_singleton]
    split_ifs <;> simp_all
  | @square s A a a' b b' hA hb hb' _ ih =>
    obtain ⟨za, za', -⟩ := hA.mid
    have zb : z ≠ b := fun e => hb (e ▸ (hA.mid.2.2.choose_spec.choose_spec.2 |> left_mem_supp))
    have zb' : z ≠ b' := fun e => hb' (e ▸ (hA.mid.2.2.choose_spec.choose_spec.2 |> left_mem_supp))
    have z0 : deg (Seven.square s a a' b b') z = 0 := by
      rw [deg_eq_zero, supp_sq]; simp [za, za', zb, zb']
    have := deg_union_le A (Seven.square s a a' b b') z
    have := deg_mono (A := A) (B := A ∪ Seven.square s a a' b b') Finset.subset_union_left z
    omega
  | @join A x x' y y' hA hy hy' _ ih =>
    obtain ⟨zx, zx', -⟩ := hA.mid
    have zy : z ≠ y := fun e => hy (e ▸ (hA.mid.2.2.choose_spec.choose_spec.2 |> left_mem_supp))
    have zy' : z ≠ y' := fun e => hy' (e ▸ (hA.mid.2.2.choose_spec.choose_spec.2 |> left_mem_supp))
    have z0 : deg {(x, y), (y', x')} z = 0 := by
      rw [deg_eq_zero]; simp [zx, zx', zy, zy']
    have := deg_union_le A {(x, y), (y', x')} z
    have := deg_mono (A := A) (B := A ∪ {(x, y), (y', x')}) Finset.subset_union_left z
    omega
  | swap _ ih => exact ih

end Seven.Obst
