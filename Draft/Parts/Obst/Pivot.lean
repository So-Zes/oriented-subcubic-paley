module

public import Draft.Parts.Arcs.Calc
public import Draft.Parts.Arcs.ObsTransport

@[expose] public section

/-!
# Chains with a β end; the pivot lemma

`FB z k A x y`: the same constructors as `Forces`, but the first end is a β end with middle vertex z (no α, no γ).

* `FB.forces`: it is a `Forces`.
* `forces_cases`: a `Forces` has no β end at all (`FN`), or it is an `FB z` for some z.
* `pivot`: if the β end z of a chain is cut off, the rest forces equal labels on the two neighbours of z:
  `FB z k A x y`, `Forces (!k) B x y`, supports meeting in x, y ⟹ `Forces true (del (A ∪ B) {z}) u u'` with
  u → z → u' in A.  Each constructor moves one piece from A to B.
-/
namespace Seven.Obst
open Seven

variable {V : Type*} [DecidableEq V]

/-- chains whose first end is a β end with middle vertex z -/
inductive FB (z : V) : Bool → Finset (V × V) → V → V → Prop
  | beta {x y} (h : [x, y, z].Nodup) : FB z false {(x, z), (z, y)} x y
  | square (s : Bool) {A a a' b b'} (h : FB z false A a a') (hb : b ∉ supp A) (hb' : b' ∉ supp A) (hn : b ≠ b') :
      FB z true (A ∪ square s a a' b b') b b'
  | join {A x x' y y'} (h : FB z true A x x') (hy : y ∉ supp A) (hy' : y' ∉ supp A) (hn : y ≠ y') :
      FB z false (A ∪ {(x, y), (y', x')}) y y'
  | swap {k A x y} (h : FB z k A x y) : FB z k A y x

/-- chains without β end -/
inductive FN : Bool → Finset (V × V) → V → V → Prop
  | alpha {x y} (h : x ≠ y) : FN false {(x, y)} x y
  | gamma {x y s t} (h : [x, y, s, t].Nodup) : FN true {(s, x), (s, y), (x, t), (y, t), (s, t)} x y
  | square (s : Bool) {A a a' b b'} (h : FN false A a a') (hb : b ∉ supp A) (hb' : b' ∉ supp A) (hn : b ≠ b') :
      FN true (A ∪ square s a a' b b') b b'
  | join {A x x' y y'} (h : FN true A x x') (hy : y ∉ supp A) (hy' : y' ∉ supp A) (hn : y ≠ y') :
      FN false (A ∪ {(x, y), (y', x')}) y y'
  | swap {k A x y} (h : FN k A x y) : FN k A y x

omit [DecidableEq V] in
theorem nodup3 {x y z : V} (h : [x, y, z].Nodup) : x ≠ y ∧ x ≠ z ∧ y ≠ z := by
  refine ⟨fun e => ?_, fun e => ?_, fun e => ?_⟩ <;> subst e <;> simp at h

theorem FB.forces {z : V} {k A x y} (h : FB z k A x y) : Forces k A x y := by
  induction h with
  | beta h => exact Forces.beta h
  | square s _ hb hb' hn ih => exact Forces.square s ih hb hb' hn
  | join _ hy hy' hn ih => exact Forces.join ih hy hy' hn
  | swap _ ih => exact Forces.swap ih

theorem FN.forces {k A} {x y : V} (h : FN k A x y) : Forces k A x y := by
  induction h with
  | alpha h => exact Forces.alpha h
  | gamma h => exact Forces.gamma h
  | square s _ hb hb' hn ih => exact Forces.square s ih hb hb' hn
  | join _ hy hy' hn ih => exact Forces.join ih hy hy' hn
  | swap _ ih => exact Forces.swap ih

theorem forces_cases {k A} {x y : V} (h : Forces k A x y) : FN k A x y ∨ ∃ z, FB z k A x y := by
  induction h with
  | alpha h => exact Or.inl (FN.alpha h)
  | beta h => exact Or.inr ⟨_, FB.beta h⟩
  | gamma h => exact Or.inl (FN.gamma h)
  | square s _ hb hb' hn ih =>
    rcases ih with ih | ⟨z, ih⟩
    · exact Or.inl (FN.square s ih hb hb' hn)
    · exact Or.inr ⟨z, FB.square s ih hb hb' hn⟩
  | join _ hy hy' hn ih =>
    rcases ih with ih | ⟨z, ih⟩
    · exact Or.inl (FN.join ih hy hy' hn)
    · exact Or.inr ⟨z, FB.join ih hy hy' hn⟩
  | swap _ ih =>
    rcases ih with ih | ⟨z, ih⟩
    · exact Or.inl (FN.swap ih)
    · exact Or.inr ⟨z, FB.swap ih⟩

theorem supp_sq (s : Bool) (a a' b b' : V) : supp (square s a a' b b') = {a, a', b, b'} := by
  cases s <;> ext v <;> simp [square, supp] <;> tauto

theorem square_flip (s : Bool) (a a' b b' : V) : square s a a' b b' = square (!s) b b' a a' := by
  cases s <;> ext ⟨u, w⟩ <;> simp [square] <;> tauto

theorem FB.mem {z : V} {k A x y} (h : FB z k A x y) : x ∈ supp A ∧ y ∈ supp A := by
  induction h with
  | beta _ => simp
  | square s _ _ _ _ _ => simp [supp_sq]
  | join _ _ _ _ _ => simp
  | swap _ ih => exact ⟨ih.2, ih.1⟩

/-- the middle vertex of the β end, with its two arcs -/
theorem FB.mid {z : V} {k A x y} (h : FB z k A x y) :
    z ≠ x ∧ z ≠ y ∧ ∃ u u', (u, z) ∈ A ∧ (z, u') ∈ A := by
  induction h with
  | @beta x y h =>
    obtain ⟨_, h2, h3⟩ := nodup3 h
    exact ⟨fun e => h2 e.symm, fun e => h3 e.symm, x, y, by simp, by simp⟩
  | @square s A a a' b b' _ hb hb' _ ih =>
    obtain ⟨-, -, u, u', h1, h2⟩ := ih
    refine ⟨fun e => hb (e ▸ left_mem_supp h2), fun e => hb' (e ▸ left_mem_supp h2), u, u', by simp [h1],
      by simp [h2]⟩
  | @join A x x' y y' _ hy hy' _ ih =>
    obtain ⟨-, -, u, u', h1, h2⟩ := ih
    refine ⟨fun e => hy (e ▸ left_mem_supp h2), fun e => hy' (e ▸ left_mem_supp h2), u, u', by simp [h1],
      by simp [h2]⟩
  | swap _ ih => exact ⟨ih.2.1, ih.1, ih.2.2⟩

/-- the pivot lemma -/
theorem pivot {z : V} {k A x y} (h : FB z k A x y) : ∀ B, Forces (!k) B x y → supp A ∩ supp B = {x, y} →
    ∃ u u', (u, z) ∈ A ∧ (z, u') ∈ A ∧ Forces true (del (A ∪ B) {z}) u u' := by
  induction h with
  | @beta x y h =>
    intro B hB d
    have hz : z ∉ supp B := by
      intro m
      have : z ∈ supp {(x, z), (z, y)} ∩ supp B := Finset.mem_inter.2 ⟨by simp, m⟩
      rw [d] at this
      obtain ⟨_, h2, h3⟩ := nodup3 h
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with e | e
      · exact h2 e.symm
      · exact h3 e.symm
    refine ⟨x, y, by simp, by simp, ?_⟩
    have e : del ({(x, z), (z, y)} ∪ B) {z} = B := by
      ext ⟨a, b⟩
      simp only [mem_del, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
      constructor
      · rintro ⟨(⟨-, rfl⟩ | ⟨rfl, -⟩) | m, h1, h2⟩
        · exact absurd rfl h2
        · exact absurd rfl h1
        · exact m
      · intro m
        exact ⟨Or.inr m, fun e => hz (e ▸ left_mem_supp m), fun e => hz (e ▸ right_mem_supp m)⟩
    rw [e]; exact hB
  | @square s A a a' b b' hA hb hb' _ ih =>
    intro B hB d
    have ha := hA.forces
    have hab : a ∈ supp A := hA.mem.1
    have hab' : a' ∈ supp A := hA.mem.2
    have nB : ∀ v ∈ supp A, v ∉ supp B := by
      intro v hv m
      have : v ∈ supp (A ∪ square s a a' b b') ∩ supp B := Finset.mem_inter.2 ⟨by simp [hv], m⟩
      rw [d] at this
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with rfl | rfl
      · exact hb hv
      · exact hb' hv
    have hB1 : Forces true (B ∪ square (!s) b b' a a') a a' :=
      Forces.square (!s) hB (nB a hab) (nB a' hab') ha.ne
    have d1 : supp A ∩ supp (B ∪ square (!s) b b' a a') = {a, a'} := by
      ext v
      constructor
      · intro hv'
        obtain ⟨hv, m⟩ := Finset.mem_inter.1 hv'
        simp only [supp_union, Finset.mem_union, supp_sq, Finset.mem_insert, Finset.mem_singleton] at m ⊢
        rcases m with m | m
        · exact absurd m (nB v hv)
        · rcases m with rfl | rfl | rfl | rfl <;>
            first | exact Or.inl rfl | exact Or.inr rfl | exact absurd hv hb | exact absurd hv hb'
      · intro hv'
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv'
        rcases hv' with rfl | rfl
        · exact Finset.mem_inter.2 ⟨hab, by simp [supp_sq]⟩
        · exact Finset.mem_inter.2 ⟨hab', by simp [supp_sq]⟩
    obtain ⟨u, u', h1, h2, hf⟩ := ih _ hB1 d1
    refine ⟨u, u', by simp [h1], by simp [h2], ?_⟩
    have e : A ∪ (B ∪ square (!s) b b' a a') = A ∪ square s a a' b b' ∪ B := by
      rw [← square_flip]; ext; simp; tauto
    rw [← e]; exact hf
  | @join A x x' y y' hA hy hy' _ ih =>
    intro B hB d
    have hx : x ∈ supp A := hA.mem.1
    have hx' : x' ∈ supp A := hA.mem.2
    have nB : ∀ v ∈ supp A, v ∉ supp B := by
      intro v hv m
      have : v ∈ supp (A ∪ {(x, y), (y', x')}) ∩ supp B := Finset.mem_inter.2 ⟨by simp [hv], m⟩
      rw [d] at this
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with rfl | rfl
      · exact hy hv
      · exact hy' hv
    have hB1 : Forces false (B ∪ {(y', x'), (x, y)}) x' x :=
      Forces.join (Forces.swap hB) (nB x' hx') (nB x hx) hA.forces.ne.symm
    have hB2 := Forces.swap hB1
    have d1 : supp A ∩ supp (B ∪ {(y', x'), (x, y)}) = {x, x'} := by
      ext v
      constructor
      · intro hv'
        obtain ⟨hv, m⟩ := Finset.mem_inter.1 hv'
        simp only [supp_union, Finset.mem_union, supp_insert, supp_singleton, Finset.mem_insert,
          Finset.mem_singleton] at m ⊢
        rcases m with m | m
        · exact absurd m (nB v hv)
        · rcases m with (rfl | rfl) | (rfl | rfl) <;>
            first | exact Or.inl rfl | exact Or.inr rfl | exact absurd hv hy | exact absurd hv hy'
      · intro hv'
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv'
        rcases hv' with rfl | rfl
        · exact Finset.mem_inter.2 ⟨hx, by simp⟩
        · exact Finset.mem_inter.2 ⟨hx', by simp⟩
    obtain ⟨u, u', h1, h2, hf⟩ := ih _ hB2 d1
    refine ⟨u, u', by simp [h1], by simp [h2], ?_⟩
    have e : A ∪ (B ∪ {(y', x'), (x, y)}) = A ∪ {(x, y), (y', x')} ∪ B := by
      ext; simp; tauto
    rw [← e]; exact hf
  | swap _ ih =>
    intro B hB d
    exact ih B (Forces.swap hB) (by rw [d, Finset.pair_comm])

end Seven.Obst
