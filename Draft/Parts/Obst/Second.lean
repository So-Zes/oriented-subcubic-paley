module

public import Draft.Parts.Obst.Pivot
public import Draft.Parts.Obst.Search

@[expose] public section

/-!
# Chains without β end and the tournament `second`

For a chain `FN k A x y` the set of label pairs `(f x, f y)` over the maps `f` of A to `second` contains one of
finitely many sets, given as bit masks (`famF` for different labels in `paley`, `famT` for equal labels). The
masks are closed under the constructors (`t_square`, `t_join`, `t_swap`), and every set of `famF` meets every
set of `famT` (`t_glue`). Hence two chains of the two kinds with the same ends glue to a map to `second`.
-/
namespace Seven.Obst
open Seven

def sT (a b : Fin 7) : Bool := arcB secondT a.val b.val
theorem sT_iff {a b : Fin 7} : sT a b = true ↔ second a b := arcB_second a b

def bit2 (m : ℕ) (p q : Fin 7) : Bool := Nat.testBit m (7 * p.val + q.val)

def famF : List ℕ := [281474976710655, 562949953421311, 248229901893631, 35184370107271, 33659067845130,
  246712085427444]
def famT : List ℕ := [562114481618943, 313365126833095, 562949953371513, 531921213915393, 279293268598848]
def fam : Bool → List ℕ
  | true => famT
  | false => famF

theorem t_alpha : ∃ m ∈ famF, ∀ p q : Fin 7, bit2 m p q = true → sT p q = true := by decide +kernel
theorem t_gamma : ∃ m ∈ famT, ∀ p q : Fin 7, bit2 m p q = true → ∃ s t : Fin 7,
    sT s p = true ∧ sT s q = true ∧ sT p t = true ∧ sT q t = true ∧ sT s t = true := by decide +kernel

def sqC (s : Bool) (r r' p q : Fin 7) : Bool :=
  if s then sT r p && sT r q && sT r' p && sT r' q else sT p r && sT q r && sT p r' && sT q r'

theorem t_square : ∀ m ∈ famF, ∀ s : Bool, ∃ m' ∈ famT, ∀ p q : Fin 7, bit2 m' p q = true →
    ∃ r r' : Fin 7, bit2 m r r' = true ∧ sqC s r r' p q = true := by decide +kernel
theorem t_join : ∀ m ∈ famT, ∃ m' ∈ famF, ∀ p q : Fin 7, bit2 m' p q = true →
    ∃ r r' : Fin 7, bit2 m r r' = true ∧ sT r p = true ∧ sT q r' = true := by decide +kernel
theorem t_swap : ∀ k : Bool, ∀ m ∈ fam k, ∃ m' ∈ fam k, ∀ p q : Fin 7, bit2 m' p q = true →
    bit2 m q p = true := by decide +kernel
theorem t_glue : ∀ m ∈ famF, ∀ m' ∈ famT, ∃ p q : Fin 7, bit2 m p q = true ∧ bit2 m' p q = true := by
  decide +kernel

variable {V : Type*} [DecidableEq V]

/-- a map to `second` -/
def SMap (A : Finset (V × V)) (f : V → Fin 7) : Prop := ∀ e ∈ A, second (f e.1) (f e.2)

omit [DecidableEq V] in
theorem SMap.mono {A B : Finset (V × V)} {f : V → Fin 7} (h : A ⊆ B) (k : SMap B f) : SMap A f :=
  fun e he => k e (h he)

theorem SMap.union {A B : Finset (V × V)} {f : V → Fin 7} (h : SMap A f) (k : SMap B f) : SMap (A ∪ B) f := by
  intro e he
  rcases Finset.mem_union.1 he with he | he
  · exact h e he
  · exact k e he

theorem SMap.update {A : Finset (V × V)} {f : V → Fin 7} {v : V} (h : SMap A f) (hv : v ∉ supp A) (p : Fin 7) :
    SMap A (Function.update f v p) := by
  intro e he
  rw [Function.update_of_ne (fun k : e.1 = v => hv (by rw [← k]; exact fst_mem_supp he)),
    Function.update_of_ne (fun k : e.2 = v => hv (by rw [← k]; exact snd_mem_supp he))]
  exact h e he

/-- every pair of the mask is realized -/
def Real2 (A : Finset (V × V)) (x y : V) (m : ℕ) : Prop :=
  ∀ p q : Fin 7, bit2 m p q = true → ∃ f : V → Fin 7, SMap A f ∧ f x = p ∧ f y = q

/-- extension by two new vertices -/
theorem two_new {A : Finset (V × V)} {f : V → Fin 7} {b b' : V} (hf : SMap A f) (hb : b ∉ supp A)
    (hb' : b' ∉ supp A) (hn : b ≠ b') (p q : Fin 7) :
    SMap A (Function.update (Function.update f b p) b' q) ∧
      Function.update (Function.update f b p) b' q b = p ∧ Function.update (Function.update f b p) b' q b' = q ∧
      ∀ v ∈ supp A, Function.update (Function.update f b p) b' q v = f v := by
  refine ⟨(hf.update hb p).update hb' q, ?_, Function.update_self _ _ _, fun v hv => ?_⟩
  · rw [Function.update_of_ne hn, Function.update_self]
  · rw [Function.update_of_ne (fun e : v = b' => hb' (by rw [← e]; exact hv)),
      Function.update_of_ne (fun e : v = b => hb (by rw [← e]; exact hv))]

theorem fn_real {k : Bool} {A : Finset (V × V)} {x y : V} (h : FN k A x y) : ∃ m ∈ fam k, Real2 A x y m := by
  induction h with
  | @alpha x y h =>
    obtain ⟨m, hm, H⟩ := t_alpha
    refine ⟨m, hm, fun p q hpq => ⟨fun v => if v = x then p else q, ?_, ite_eq_left rfl, ite_eq_right (Ne.symm h)⟩⟩
    intro e he
    rw [Finset.mem_singleton] at he
    subst he
    show second (if x = x then p else q) (if y = x then p else q)
    rw [ite_eq_left rfl, ite_eq_right (Ne.symm h)]
    exact sT_iff.1 (H p q hpq)
  | @gamma x y s t h =>
    obtain ⟨m, hm, H⟩ := t_gamma
    have xy : x ≠ y := by rintro rfl; simp at h
    have xs : x ≠ s := by rintro rfl; simp at h
    have xt : x ≠ t := by rintro rfl; simp at h
    have ys : y ≠ s := by rintro rfl; simp at h
    have yt : y ≠ t := by rintro rfl; simp at h
    have st : s ≠ t := by rintro rfl; simp at h
    refine ⟨m, hm, fun p q hpq => ?_⟩
    obtain ⟨s0, t0, c1, c2, c3, c4, c5⟩ := H p q hpq
    let f : V → Fin 7 := fun v => if v = x then p else if v = y then q else if v = s then s0 else t0
    have fx : f x = p := ite_eq_left rfl
    have fy : f y = q := by simp only [f]; split_ifs <;> first | rfl | simp_all
    have fs : f s = s0 := by simp only [f]; split_ifs <;> first | rfl | simp_all
    have ft : f t = t0 := by simp only [f]; split_ifs <;> first | rfl | simp_all
    refine ⟨f, ?_, fx, fy⟩
    intro e he
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl | rfl
    · simp only [fs, fx]; exact sT_iff.1 c1
    · simp only [fs, fy]; exact sT_iff.1 c2
    · simp only [fx, ft]; exact sT_iff.1 c3
    · simp only [fy, ft]; exact sT_iff.1 c4
    · simp only [fs, ft]; exact sT_iff.1 c5
  | @square s C a a' b b' hC hb hb' hn ih =>
    obtain ⟨m, hm, R⟩ := ih
    obtain ⟨m', hm', H⟩ := t_square m hm s
    refine ⟨m', hm', fun p q hpq => ?_⟩
    obtain ⟨r, r', hrr, c⟩ := H p q hpq
    obtain ⟨f, hf, fa, fa'⟩ := R r r' hrr
    obtain ⟨hg, gb, gb', gC⟩ := two_new hf hb hb' hn p q
    have ga := gC a hC.forces.left_mem
    have ga' := gC a' hC.forces.right_mem
    rw [fa] at ga
    rw [fa'] at ga'
    refine ⟨_, hg.union ?_, gb, gb'⟩
    intro e he
    cases s
    · have c : (sT p r && sT q r && sT p r' && sT q r') = true := c
      simp only [Bool.and_eq_true] at c
      have he : e ∈ ({(b, a), (b', a), (b, a'), (b', a')} : Finset (V × V)) := he
      simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl | rfl
      · simp only [gb, ga]; exact sT_iff.1 c.1.1.1
      · simp only [gb', ga]; exact sT_iff.1 c.1.1.2
      · simp only [gb, ga']; exact sT_iff.1 c.1.2
      · simp only [gb', ga']; exact sT_iff.1 c.2
    · have c : (sT r p && sT r q && sT r' p && sT r' q) = true := c
      simp only [Bool.and_eq_true] at c
      have he : e ∈ ({(a, b), (a, b'), (a', b), (a', b')} : Finset (V × V)) := he
      simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl | rfl
      · simp only [gb, ga]; exact sT_iff.1 c.1.1.1
      · simp only [gb', ga]; exact sT_iff.1 c.1.1.2
      · simp only [gb, ga']; exact sT_iff.1 c.1.2
      · simp only [gb', ga']; exact sT_iff.1 c.2
  | @join C x x' y y' hC hy hy' hn ih =>
    obtain ⟨m, hm, R⟩ := ih
    obtain ⟨m', hm', H⟩ := t_join m hm
    refine ⟨m', hm', fun p q hpq => ?_⟩
    obtain ⟨r, r', hrr, c1, c2⟩ := H p q hpq
    obtain ⟨f, hf, fx, fx'⟩ := R r r' hrr
    obtain ⟨hg, gy, gy', gC⟩ := two_new hf hy hy' hn p q
    have gx := gC x hC.forces.left_mem
    have gx' := gC x' hC.forces.right_mem
    rw [fx] at gx
    rw [fx'] at gx'
    refine ⟨_, hg.union ?_, gy, gy'⟩
    intro e he
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl
    · simp only [gx, gy]; exact sT_iff.1 c1
    · simp only [gy', gx']; exact sT_iff.1 c2
  | @swap k A x y _ ih =>
    obtain ⟨m, hm, R⟩ := ih
    obtain ⟨m', hm', H⟩ := t_swap k m hm
    refine ⟨m', hm', fun p q hpq => ?_⟩
    obtain ⟨f, hf, fx, fy⟩ := R q p (H p q hpq)
    exact ⟨f, hf, fy, fx⟩

/-- two maps that agree on the common vertices glue -/
theorem SMap.glue {A B : Finset (V × V)} {fA fB : V → Fin 7} (hA : SMap A fA) (hB : SMap B fB)
    (agree : ∀ v ∈ supp A, v ∈ supp B → fA v = fB v) :
    SMap (A ∪ B) (fun v => if v ∈ supp A then fA v else fB v) := by
  have eA : ∀ v ∈ supp A, (if v ∈ supp A then fA v else fB v) = fA v := fun v hv => ite_eq_left hv
  have eB : ∀ v ∈ supp B, (if v ∈ supp A then fA v else fB v) = fB v := by
    intro v hv
    by_cases h : v ∈ supp A
    · rw [ite_eq_left h]; exact agree v h hv
    · exact ite_eq_right h
  intro e he
  rcases Finset.mem_union.1 he with he | he
  · show second (if e.1 ∈ supp A then fA e.1 else fB e.1) (if e.2 ∈ supp A then fA e.2 else fB e.2)
    rw [eA _ (fst_mem_supp he), eA _ (snd_mem_supp he)]; exact hA e he
  · show second (if e.1 ∈ supp A then fA e.1 else fB e.1) (if e.2 ∈ supp A then fA e.2 else fB e.2)
    rw [eB _ (fst_mem_supp he), eB _ (snd_mem_supp he)]; exact hB e he

/-- a chain without β end of each kind with the same ends: a map to `second` -/
theorem fn_glue {A B : Finset (V × V)} {x y : V} (hA : FN false A x y) (hB : FN true B x y)
    (d : supp A ∩ supp B = {x, y}) : ∃ f : V → Fin 7, SMap (A ∪ B) f := by
  obtain ⟨mA, hmA, RA⟩ := fn_real hA
  obtain ⟨mB, hmB, RB⟩ := fn_real hB
  obtain ⟨p, q, h1, h2⟩ := t_glue mA hmA mB hmB
  obtain ⟨fA, hfA, ax, ay⟩ := RA p q h1
  obtain ⟨fB, hfB, bx, by'⟩ := RB p q h2
  refine ⟨_, hfA.glue hfB fun v ha hb => ?_⟩
  have : v ∈ supp A ∩ supp B := Finset.mem_inter.2 ⟨ha, hb⟩
  rw [d, Finset.mem_insert, Finset.mem_singleton] at this
  rcases this with rfl | rfl
  · rw [ax, bx]
  · rw [ay, by']

end Seven.Obst
