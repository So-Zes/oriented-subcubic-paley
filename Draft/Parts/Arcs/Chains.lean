module

public import Draft.Parts.Arcs.Interface

@[expose] public section

/-!
# Local structure of the members of the list

For `Forces k A x y` the invariant `Inv k A x y` is proved by induction: every vertex other than x, y has three
different neighbours, or two neighbours on a 4-cycle which avoids it, or (only for k = false) its neighbours are x
and y; for k = true the pair x, y lies on a 4-cycle, is not adjacent, and A is robust; for k = false, A is an end of
type α or β, or contains a robust part which avoids x and y.

Consequences: `Obstruction.inner` (`Stmt.ObstructionInner`), `Obstruction.robust` (`Stmt.ObstructionRobust`),
`Obstruction.few` (at most two vertices with fewer than three neighbours) and `Obstruction.cut_le`
(`Stmt.ObstructionCut`: inside a subcubic oriented graph a member of the list is attached by at most two arcs).
-/
namespace Seven

section Chain
variable {V : Type*} [DecidableEq V] {A B S : Finset (V × V)} {x y a a' b b' v : V} {k s : Bool}

/-- two different neighbours -/
def TwoNb (A : Finset (V × V)) (x : V) : Prop := ∃ p q, p ≠ q ∧ Nb A x p ∧ Nb A x q
/-- the possibilities for a vertex other than the two ends -/
def Inner (k : Bool) (A : Finset (V × V)) (x y v : V) : Prop :=
  Three A v ∨ OnCyc A v ∨ (k = false ∧ Nb A v x ∧ Nb A v y)
/-- an end of type α or β -/
def IsEnd (A : Finset (V × V)) (x y : V) : Prop :=
  A = {(x, y)} ∨ A = {(y, x)} ∨ ∃ z, z ≠ x ∧ z ≠ y ∧ (A = {(x, z), (z, y)} ∨ A = {(y, z), (z, x)})

omit [DecidableEq V] in
theorem Cyc4.mono (i : A ⊆ B) (h : Cyc4 A a a' b b') : Cyc4 B a a' b b' := by
  obtain ⟨p, q, r, t⟩ := h
  exact ⟨p.mono i, q.mono i, r.mono i, t.mono i⟩
omit [DecidableEq V] in
theorem Cyc4.swap (h : Cyc4 A a a' b b') : Cyc4 A a' a b b' := by
  obtain ⟨p, q, r, t⟩ := h
  exact ⟨q, p, t, r⟩
omit [DecidableEq V] in
theorem OnCyc.mono (i : A ⊆ B) (h : OnCyc A v) : OnCyc B v := by
  obtain ⟨a, a', b, b', p, q, r, t, h1, h2, h3⟩ := h
  exact ⟨a, a', b, b', p, q, r, t, h1.mono i, h2.mono i, Cyc4.mono i h3⟩
omit [DecidableEq V] in
theorem Inner.swap (h : Inner k A x y v) : Inner k A y x v := by
  rcases h with h | h | ⟨h1, h2, h3⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr ⟨h1, h3, h2⟩)
theorem IsEnd.swap (h : IsEnd A x y) : IsEnd A y x := by
  rcases h with h | h | ⟨z, p, q, h | h⟩
  · exact Or.inr (Or.inl h)
  · exact Or.inl h
  · exact Or.inr (Or.inr ⟨z, q, p, Or.inr h⟩)
  · exact Or.inr (Or.inr ⟨z, q, p, Or.inl h⟩)

omit [DecidableEq V] in
theorem noloop_of (h : ∀ e ∈ A, e.1 ≠ e.2) (v : V) : ¬ Nb A v v :=
  fun n => n.elim (fun n => h _ n rfl) fun n => h _ n rfl

theorem square_true : square true a a' b b' = {(a, b), (a, b'), (a', b), (a', b')} := rfl
theorem square_false : square false a a' b b' = {(b, a), (b', a), (b, a'), (b', a')} := rfl

theorem nb_square : Nb (square s a a' b b') x y ↔
    ((x = a ∨ x = a') ∧ (y = b ∨ y = b')) ∨ ((x = b ∨ x = b') ∧ (y = a ∨ y = a')) := by
  cases s <;> simp only [square_true, square_false, Nb, Finset.mem_insert, Finset.mem_singleton,
    Prod.mk.injEq] <;> tauto
theorem mem_supp_square : v ∈ supp (square s a a' b b') ↔ v = a ∨ v = a' ∨ v = b ∨ v = b' := by
  rw [mem_supp]
  simp only [nb_square]
  constructor
  · rintro ⟨w, h⟩; tauto
  · rintro (h | h | h | h)
    · exact ⟨b, Or.inl ⟨Or.inl h, Or.inl rfl⟩⟩
    · exact ⟨b, Or.inl ⟨Or.inr h, Or.inl rfl⟩⟩
    · exact ⟨a, Or.inr ⟨Or.inl h, Or.inl rfl⟩⟩
    · exact ⟨a, Or.inr ⟨Or.inr h, Or.inl rfl⟩⟩

/-- the invariant of `Forces` -/
structure Inv (k : Bool) (A : Finset (V × V)) (x y : V) : Prop where
  ne : x ≠ y
  memx : x ∈ supp A
  memy : y ∈ supp A
  noloop : ∀ v, ¬ Nb A v v
  inner : ∀ v ∈ supp A, v ≠ x → v ≠ y → Inner k A x y v
  twox : k = true → TwoNb A x
  twoy : k = true → TwoNb A y
  pair : k = true → ∃ b b', b ≠ b' ∧ Cyc4 A x y b b'
  nadj : k = true → ¬ Nb A x y
  robust : k = true → Robust A
  part : k = false → IsEnd A x y ∨ ∃ R ⊆ A, Robust R ∧ x ∉ supp R ∧ y ∉ supp R
  few : ∀ u ∈ supp A, ∀ w ∈ supp A, u ≠ x → u ≠ y → w ≠ x → w ≠ y → ¬ Three A u → ¬ Three A w → u = w

theorem Inv.swap (h : Inv k A x y) : Inv k A y x where
  ne := h.ne.symm
  memx := h.memy
  memy := h.memx
  noloop := h.noloop
  inner v hv p q := (h.inner v hv q p).swap
  twox := h.twoy
  twoy := h.twox
  pair r := by obtain ⟨b, b', n, c⟩ := h.pair r; exact ⟨b, b', n, c.swap⟩
  nadj r n := h.nadj r n.symm
  robust := h.robust
  part r := (h.part r).imp IsEnd.swap fun ⟨R, i, a, b, c⟩ => ⟨R, i, a, c, b⟩
  few u hu w hw p q p' q' nu nw := h.few u hu w hw q p q' p' nu nw

/-! ### explicit robust pieces -/

theorem robust_of_list {m : ℕ} (g : Fin m → V) (hg : Function.Injective g) (l : List (Fin m × Fin m))
    (hl : robustB l = true) (sub : ∀ e ∈ l, (g e.1, g e.2) ∈ A) : Robust A := by
  refine ((robust_of_robustB hl).ren hg.injOn).mono fun e he => ?_
  obtain ⟨c, hc, rfl⟩ := mem_ren.1 he
  exact sub c (List.mem_toFinset.1 hc)

omit [DecidableEq V] in
theorem inj4 {p q r t : V} (h1 : p ≠ q) (h2 : p ≠ r) (h3 : p ≠ t) (h4 : q ≠ r) (h5 : q ≠ t) (h6 : r ≠ t) :
    Function.Injective ![p, q, r, t] := by
  intro i j e
  fin_cases i <;> fin_cases j <;> simp_all
omit [DecidableEq V] in
theorem inj5 {p q r t u : V} (h1 : p ≠ q) (h2 : p ≠ r) (h3 : p ≠ t) (h4 : q ≠ r) (h5 : q ≠ t) (h6 : r ≠ t)
    (h7 : p ≠ u) (h8 : q ≠ u) (h9 : r ≠ u) (h10 : t ≠ u) : Function.Injective ![p, q, r, t, u] := by
  intro i j e
  fin_cases i <;> fin_cases j <;> simp_all

/-- an end together with the next square -/
theorem robust_end_square (e : IsEnd A a a') (h1 : a ≠ a') (h2 : b ≠ b') (hb : b ∉ supp A) (hb' : b' ∉ supp A)
    (ha : a ∈ supp A) (ha' : a' ∈ supp A) : Robust (A ∪ square s a a' b b') := by
  have ab : a ≠ b := fun r => hb (r ▸ ha)
  have ab' : a ≠ b' := fun r => hb' (r ▸ ha)
  have a'b : a' ≠ b := fun r => hb (r ▸ ha')
  have a'b' : a' ≠ b' := fun r => hb' (r ▸ ha')
  have i4 := inj4 h1 ab ab' a'b a'b' h2
  rcases e with rfl | rfl | ⟨z, za, za', rfl | rfl⟩
  · cases s
    · exact robust_of_list ![a, a', b, b'] i4 [(0, 1), (2, 0), (3, 0), (2, 1), (3, 1)] (by decide +kernel)
        (by simp [square_false])
    · exact robust_of_list ![a, a', b, b'] i4 [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3)] (by decide +kernel)
        (by simp [square_true])
  · cases s
    · exact robust_of_list ![a, a', b, b'] i4 [(1, 0), (2, 0), (3, 0), (2, 1), (3, 1)] (by decide +kernel)
        (by simp [square_false])
    · exact robust_of_list ![a, a', b, b'] i4 [(1, 0), (0, 2), (0, 3), (1, 2), (1, 3)] (by decide +kernel)
        (by simp [square_true])
  · have zb : b ≠ z := fun r => hb (by rw [r]; simp)
    have zb' : b' ≠ z := fun r => hb' (by rw [r]; simp)
    have i5 := inj5 h1 ab ab' a'b a'b' h2 za.symm za'.symm zb zb'
    cases s
    · exact robust_of_list ![a, a', b, b', z] i5 [(0, 4), (4, 1), (2, 0), (3, 0), (2, 1), (3, 1)]
        (by decide +kernel) (by simp [square_false])
    · exact robust_of_list ![a, a', b, b', z] i5 [(0, 4), (4, 1), (0, 2), (0, 3), (1, 2), (1, 3)]
        (by decide +kernel) (by simp [square_true])
  · have zb : b ≠ z := fun r => hb (by rw [r]; simp)
    have zb' : b' ≠ z := fun r => hb' (by rw [r]; simp)
    have i5 := inj5 h1 ab ab' a'b a'b' h2 za.symm za'.symm zb zb'
    cases s
    · exact robust_of_list ![a, a', b, b', z] i5 [(1, 4), (4, 0), (2, 0), (3, 0), (2, 1), (3, 1)]
        (by decide +kernel) (by simp [square_false])
    · exact robust_of_list ![a, a', b, b', z] i5 [(1, 4), (4, 0), (0, 2), (0, 3), (1, 2), (1, 3)]
        (by decide +kernel) (by simp [square_true])

/-! ### the induction, one lemma for each constructor -/

theorem inv_alpha (h : x ≠ y) : Inv false {(x, y)} x y := by
  refine ⟨h, by simp, by simp, noloop_of fun e he => ?_, fun v hv p q => ?_,
    fun r => absurd r (by decide), fun r => absurd r (by decide), fun r => absurd r (by decide),
    fun r => absurd r (by decide), fun r => absurd r (by decide), fun _ => Or.inl (Or.inl rfl),
    fun u hu _ _ p q _ _ _ _ => ?_⟩
  · rw [Finset.mem_singleton] at he
    subst he
    exact h
  · rw [supp_singleton] at hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with e | e
    exacts [absurd e p, absurd e q]
  · rw [supp_singleton] at hu
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with e | e
    exacts [absurd e p, absurd e q]

theorem inv_beta {z : V} (h : [x, y, z].Nodup) : Inv false {(x, z), (z, y)} x y := by
  have xy : x ≠ y := fun e => by simp [e] at h
  have xz : x ≠ z := fun e => by simp [e] at h
  have yz : y ≠ z := fun e => by simp [e] at h
  refine ⟨xy, by simp, by simp, noloop_of fun e he => ?_, fun v hv p q => ?_,
    fun r => absurd r (by decide), fun r => absurd r (by decide), fun r => absurd r (by decide),
    fun r => absurd r (by decide), fun r => absurd r (by decide),
    fun _ => Or.inl (Or.inr (Or.inr ⟨z, xz.symm, yz.symm, Or.inl rfl⟩)), fun u hu w hw p q p' q' _ _ => ?_⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl
    exacts [xz, yz.symm]
  · simp only [supp_insert, supp_singleton, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hv
    have e : v = z := by tauto
    rw [e]
    exact Or.inr (Or.inr ⟨rfl, by simp, by simp⟩)
  · simp only [supp_insert, supp_singleton, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hu hw
    have e1 : u = z := by tauto
    have e2 : w = z := by tauto
    rw [e1, e2]

theorem inv_gamma {c d : V} (h : [x, y, c, d].Nodup) :
    Inv true {(c, x), (c, y), (x, d), (y, d), (c, d)} x y := by
  have xy : x ≠ y := fun e => by simp [e] at h
  have xc : x ≠ c := fun e => by simp [e] at h
  have xd : x ≠ d := fun e => by simp [e] at h
  have yc : y ≠ c := fun e => by simp [e] at h
  have yd : y ≠ d := fun e => by simp [e] at h
  have cd : c ≠ d := fun e => by simp [e] at h
  have three : ∀ v ∈ supp ({(c, x), (c, y), (x, d), (y, d), (c, d)} : Finset (V × V)), v ≠ x → v ≠ y →
      Three ({(c, x), (c, y), (x, d), (y, d), (c, d)} : Finset (V × V)) v := by
    intro v hv p q
    simp only [supp_insert, supp_singleton, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hv
    have e : v = c ∨ v = d := by tauto
    rcases e with e | e <;> rw [e]
    · exact ⟨x, y, d, xy, xd, yd, by simp, by simp, by simp⟩
    · exact ⟨x, y, c, xy, xc, yc, by simp, by simp, by simp⟩
  refine ⟨xy, by simp, by simp, noloop_of fun e he => ?_, fun v hv p q => Or.inl (three v hv p q),
    fun _ => ⟨c, d, cd, by simp, by simp⟩, fun _ => ⟨c, d, cd, by simp, by simp⟩,
    fun _ => ⟨c, d, cd, by simp, by simp, by simp, by simp⟩, fun _ n => ?_, fun _ => ?_,
    fun r => absurd r (by decide), fun u hu _ _ p q _ _ nu _ => absurd (three u hu p q) nu⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl | rfl
    exacts [xc.symm, yc.symm, xd, yd, cd]
  · simp only [nb_insert, nb_singleton] at n
    rcases n with ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩ |
      ⟨e1, e2⟩ | ⟨e1, e2⟩ <;>
      first | exact xc e1 | exact xd e1 | exact xy e1 | exact yc e2 | exact yd e2
  · exact robust_of_list ![x, y, c, d] (inj4 xy xc xd yc yd cd) [(2, 0), (2, 1), (0, 3), (1, 3), (2, 3)]
      (by decide +kernel) (by simp)

theorem inv_square (ih : Inv false A a a') (hb : b ∉ supp A) (hb' : b' ∉ supp A) (hn : b ≠ b') :
    Inv true (A ∪ square s a a' b b') b b' := by
  have ha := ih.memx
  have ha' := ih.memy
  have aa := ih.ne
  have i : A ⊆ A ∪ square s a a' b b' := Finset.subset_union_left
  have j : square s a a' b b' ⊆ A ∪ square s a a' b b' := Finset.subset_union_right
  have ab : a ≠ b := fun r => hb (r ▸ ha)
  have ab' : a ≠ b' := fun r => hb' (r ▸ ha)
  have a'b : a' ≠ b := fun r => hb (r ▸ ha')
  have a'b' : a' ≠ b' := fun r => hb' (r ▸ ha')
  have sq : ∀ p q, Nb (square s a a' b b') p q ↔
      ((p = a ∨ p = a') ∧ (q = b ∨ q = b')) ∨ ((p = b ∨ p = b') ∧ (q = a ∨ q = a')) := fun p q => nb_square
  have nab : ∀ p q, (p = a ∨ p = a') → (q = b ∨ q = b') → Nb (A ∪ square s a a' b b') p q :=
    fun p q h1 h2 => ((sq p q).2 (Or.inl ⟨h1, h2⟩)).mono j
  have nba : ∀ p q, (p = b ∨ p = b') → (q = a ∨ q = a') → Nb (A ∪ square s a a' b b') p q :=
    fun p q h1 h2 => ((sq p q).2 (Or.inr ⟨h1, h2⟩)).mono j
  have nbA : ∀ p q, Nb A p q → p ≠ b ∧ p ≠ b' := fun p q n =>
    ⟨fun r => hb (r ▸ n.left_mem), fun r => hb' (r ▸ n.left_mem)⟩
  have dis : ∀ c, (c = a ∨ c = a') → (c = b ∨ c = b') → False := by
    rintro c (e | e) (f | f)
    · exact ab (e.symm.trans f)
    · exact ab' (e.symm.trans f)
    · exact a'b (e.symm.trans f)
    · exact a'b' (e.symm.trans f)
  have ta : ∀ c, c ∈ supp A → (c = a ∨ c = a') → Three (A ∪ square s a a' b b') c := by
    intro c hc e
    obtain ⟨w, hw⟩ := mem_supp.1 hc
    have := nbA _ _ hw.symm
    exact ⟨b, b', w, hn, fun r => this.1 r.symm, fun r => this.2 r.symm, nab c b e (Or.inl rfl),
      nab c b' e (Or.inr rfl), hw.mono i⟩
  refine ⟨hn, (nba b a (Or.inl rfl) (Or.inl rfl)).left_mem, (nba b' a (Or.inr rfl) (Or.inl rfl)).left_mem,
    fun v n => ?_, fun v hv p q => ?_,
    fun _ => ⟨a, a', aa, nba b a (Or.inl rfl) (Or.inl rfl), nba b a' (Or.inl rfl) (Or.inr rfl)⟩,
    fun _ => ⟨a, a', aa, nba b' a (Or.inr rfl) (Or.inl rfl), nba b' a' (Or.inr rfl) (Or.inr rfl)⟩,
    fun _ => ⟨a, a', aa, nba b a (Or.inl rfl) (Or.inl rfl), nba b' a (Or.inr rfl) (Or.inl rfl),
      nba b a' (Or.inl rfl) (Or.inr rfl), nba b' a' (Or.inr rfl) (Or.inr rfl)⟩,
    fun _ n => ?_, fun _ => ?_, fun r => absurd r (by decide), fun u hu w hw p q p' q' nu nw => ?_⟩
  · rcases nb_union.1 n with n | n
    · exact ih.noloop v n
    · rcases (sq v v).1 n with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact dis v h1 h2
      · exact dis v h2 h1
  · by_cases va : v = a ∨ v = a'
    · exact Or.inl (ta v (by rcases va with e | e <;> rw [e] <;> assumption) va)
    rw [supp_union, Finset.mem_union] at hv
    rcases hv with hv | hv
    · rcases ih.inner v hv (fun e => va (Or.inl e)) (fun e => va (Or.inr e)) with t | t | ⟨_, n1, n2⟩
      · exact Or.inl (t.mono i)
      · exact Or.inr (Or.inl (t.mono i))
      · exact Or.inr (Or.inl ⟨a, a', b, b', aa, hn, fun r => hb (r ▸ hv), fun r => hb' (r ▸ hv),
          n1.mono i, n2.mono i, nab a b (Or.inl rfl) (Or.inl rfl), nab a' b (Or.inr rfl) (Or.inl rfl),
          nab a b' (Or.inl rfl) (Or.inr rfl), nab a' b' (Or.inr rfl) (Or.inr rfl)⟩)
    · rw [mem_supp_square] at hv
      rcases hv with e | e | e | e
      exacts [absurd (Or.inl e) va, absurd (Or.inr e) va, absurd e p, absurd e q]
  · rcases nb_union.1 n with n | n
    · exact (nbA _ _ n).1 rfl
    · rcases (sq b b').1 n with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact dis b h1 (Or.inl rfl)
      · exact dis b' h2 (Or.inr rfl)
  · rcases ih.part rfl with e | ⟨R, hR, rob, _, _⟩
    · exact robust_end_square e aa hn hb hb' ha ha'
    · exact rob.mono (hR.trans i)
  · have mem : ∀ v ∈ supp (A ∪ square s a a' b b'), v ≠ b → v ≠ b' → ¬ Three (A ∪ square s a a' b b') v →
        v ∈ supp A ∧ v ≠ a ∧ v ≠ a' := by
      intro v hv p q nv
      have na : ¬ (v = a ∨ v = a') := fun va =>
        nv (ta v (by rcases va with e | e <;> rw [e] <;> assumption) va)
      refine ⟨?_, fun e => na (Or.inl e), fun e => na (Or.inr e)⟩
      rw [supp_union, Finset.mem_union, mem_supp_square] at hv
      rcases hv with hv | e | e | e | e
      exacts [hv, absurd (Or.inl e) na, absurd (Or.inr e) na, absurd e p, absurd e q]
    obtain ⟨mu, ua, ua'⟩ := mem u hu p q nu
    obtain ⟨mw, wa, wa'⟩ := mem w hw p' q' nw
    exact ih.few u mu w mw ua ua' wa wa' (fun t => nu (t.mono i)) (fun t => nw (t.mono i))

theorem inv_join {x' y' : V} (ih : Inv true A x x') (hy : y ∉ supp A) (hy' : y' ∉ supp A) (hn : y ≠ y') :
    Inv false (A ∪ {(x, y), (y', x')}) y y' := by
  have hx := ih.memx
  have hx' := ih.memy
  have i : A ⊆ A ∪ {(x, y), (y', x')} := Finset.subset_union_left
  have j : {(x, y), (y', x')} ⊆ A ∪ {(x, y), (y', x')} := Finset.subset_union_right
  have nbJ : ∀ p q, Nb {(x, y), (y', x')} p q ↔
      (p = x ∧ q = y) ∨ (p = y ∧ q = x) ∨ (p = y' ∧ q = x') ∨ (p = x' ∧ q = y') := fun p q => by
    simp only [nb_insert, nb_singleton]
  have fy : ∀ c, c ∈ supp A → c ≠ y := fun c m e => hy (e ▸ m)
  have fy' : ∀ c, c ∈ supp A → c ≠ y' := fun c m e => hy' (e ▸ m)
  have tx : ∀ c d, TwoNb A c → Nb {(x, y), (y', x')} c d → d ∉ supp A →
      Three (A ∪ {(x, y), (y', x')}) c := by
    intro c d tw nd hd
    obtain ⟨p', q', n, h1, h2⟩ := tw
    exact ⟨p', q', d, n, fun r => hd (r ▸ h1.right_mem), fun r => hd (r ▸ h2.right_mem), h1.mono i,
      h2.mono i, nd.mono j⟩
  refine ⟨hn, (((nbJ y x).2 (Or.inr (Or.inl ⟨rfl, rfl⟩))).mono j).left_mem,
    (((nbJ y' x').2 (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))).mono j).left_mem,
    fun v n => ?_, fun v hv p q => ?_,
    fun r => absurd r (by decide), fun r => absurd r (by decide), fun r => absurd r (by decide),
    fun r => absurd r (by decide), fun r => absurd r (by decide), fun _ => Or.inr ⟨A, i, ih.robust rfl, hy, hy'⟩,
    fun u hu w hw p q p' q' nu nw => ?_⟩
  · rcases nb_union.1 n with n | n
    · exact ih.noloop v n
    · rcases (nbJ v v).1 n with ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩
      · exact fy x hx (e1.symm.trans e2)
      · exact fy x hx (e2.symm.trans e1)
      · exact fy' x' hx' (e2.symm.trans e1)
      · exact fy' x' hx' (e1.symm.trans e2)
  · have hvA : v ∈ supp A := by
      rw [supp_union, Finset.mem_union] at hv
      rcases hv with hv | hv
      · exact hv
      · simp only [supp_insert, supp_singleton, Finset.mem_union, Finset.mem_insert,
          Finset.mem_singleton] at hv
        rcases hv with (e | e) | (e | e)
        · rw [e]; exact hx
        · exact absurd e p
        · exact absurd e q
        · rw [e]; exact hx'
    by_cases vx : v = x
    · rw [vx]; exact Or.inl (tx x y (ih.twox rfl) ((nbJ x y).2 (Or.inl ⟨rfl, rfl⟩)) hy)
    by_cases vx' : v = x'
    · rw [vx']
      exact Or.inl (tx x' y' (ih.twoy rfl) ((nbJ x' y').2 (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))) hy')
    rcases ih.inner v hvA vx vx' with t | t | ⟨e, _⟩
    · exact Or.inl (t.mono i)
    · exact Or.inr (Or.inl (t.mono i))
    · exact absurd e (by decide)
  · have mem : ∀ v ∈ supp (A ∪ {(x, y), (y', x')}), v ≠ y → v ≠ y' →
        ¬ Three (A ∪ {(x, y), (y', x')}) v → v ∈ supp A ∧ v ≠ x ∧ v ≠ x' := by
      intro v hv p q nv
      have hvA : v ∈ supp A := by
        rw [supp_union, Finset.mem_union] at hv
        rcases hv with hv | hv
        · exact hv
        · simp only [supp_insert, supp_singleton, Finset.mem_union, Finset.mem_insert,
            Finset.mem_singleton] at hv
          rcases hv with (e | e) | (e | e)
          · rw [e]; exact hx
          · exact absurd e p
          · exact absurd e q
          · rw [e]; exact hx'
      refine ⟨hvA, fun e => nv ?_, fun e => nv ?_⟩
      · rw [e]; exact tx x y (ih.twox rfl) ((nbJ x y).2 (Or.inl ⟨rfl, rfl⟩)) hy
      · rw [e]; exact tx x' y' (ih.twoy rfl) ((nbJ x' y').2 (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))) hy'
    obtain ⟨mu, ux, ux'⟩ := mem u hu p q nu
    obtain ⟨mw, wx, wx'⟩ := mem w hw p' q' nw
    exact ih.few u mu w mw ux ux' wx wx' (fun t => nu (t.mono i)) (fun t => nw (t.mono i))

theorem forces_inv (h : Forces k A x y) : Inv k A x y := by
  induction h with
  | alpha h => exact inv_alpha h
  | beta h => exact inv_beta h
  | gamma h => exact inv_gamma h
  | square s h hb hb' hn ih => exact inv_square ih hb hb' hn
  | join h hy hy' hn ih => exact inv_join ih hy hy' hn
  | swap h ih => exact ih.swap

/-! ### chains -/

theorem end_three (hA : Inv false A x y) (hB : Inv true B x y) (d : supp A ∩ supp B = {x, y}) :
    Three (A ∪ B) x := by
  obtain ⟨p, q, n, h1, h2⟩ := hB.twox rfl
  obtain ⟨w, hw⟩ := mem_supp.1 hA.memx
  have other : ∀ r, Nb B x r → w ≠ r := by
    intro r hr e
    have m : r ∈ supp A ∩ supp B := Finset.mem_inter.2 ⟨e ▸ hw.right_mem, hr.right_mem⟩
    rw [d] at m
    simp only [Finset.mem_insert, Finset.mem_singleton] at m
    rcases m with m | m
    · rw [m] at hr; exact hB.noloop x hr
    · rw [m] at hr; exact hB.nadj rfl hr
  exact ⟨p, q, w, n, fun r => other p h1 r.symm, fun r => other q h2 r.symm,
    h1.mono Finset.subset_union_right, h2.mono Finset.subset_union_right, hw.mono Finset.subset_union_left⟩

theorem chain_inner (hA : Inv false A x y) (hB : Inv true B x y) (d : supp A ∩ supp B = {x, y}) :
    ∀ v ∈ supp (A ∪ B), Three (A ∪ B) v ∨ OnCyc (A ∪ B) v := by
  intro v hv
  have iA : A ⊆ A ∪ B := Finset.subset_union_left
  have iB : B ⊆ A ∪ B := Finset.subset_union_right
  by_cases vx : v = x
  · rw [vx]; exact Or.inl (end_three hA hB d)
  by_cases vy : v = y
  · rw [vy]
    exact Or.inl (end_three hA.swap hB.swap (by rw [d, Finset.pair_comm]))
  have both : v ∈ supp A → v ∉ supp B := fun a b => by
    have m : v ∈ supp A ∩ supp B := Finset.mem_inter.2 ⟨a, b⟩
    rw [d] at m
    simp only [Finset.mem_insert, Finset.mem_singleton] at m
    tauto
  rw [supp_union, Finset.mem_union] at hv
  rcases hv with h | h
  · rcases hA.inner v h vx vy with t | t | ⟨_, n1, n2⟩
    · exact Or.inl (t.mono iA)
    · exact Or.inr (t.mono iA)
    · obtain ⟨b, b', n, c⟩ := hB.pair rfl
      obtain ⟨c1, c2, c3, c4⟩ := c
      have nb : v ∉ supp B := both h
      exact Or.inr ⟨x, y, b, b', hA.ne, n, fun r => nb (r ▸ c1.right_mem), fun r => nb (r ▸ c3.right_mem),
        n1.mono iA, n2.mono iA, c1.mono iB, c2.mono iB, c3.mono iB, c4.mono iB⟩
  · rcases hB.inner v h vx vy with t | t | ⟨e, _⟩
    · exact Or.inl (t.mono iB)
    · exact Or.inr (t.mono iB)
    · exact absurd e (by decide)

/-! ### the members of the list -/

theorem supp_toFinset_swap (l : List (Fin 8 × Fin 8)) :
    supp (l.map Prod.swap).toFinset = supp l.toFinset := by
  rw [← supp_rev (A := l.toFinset)]
  congr 1
  ext e
  simp [rev]

theorem sporadic_three : ∀ l ∈ sporadic, threeB l = true ∧ threeB (l.map Prod.swap) = true := by
  decide +kernel
theorem sporadic_robust : ∀ l ∈ sporadic, robustB l = true ∧ robustB (l.map Prod.swap) = true := by
  decide +kernel

theorem Obstruction.inner (h : Obstruction S) : ∀ v ∈ supp S, Three S v ∨ OnCyc S v := by
  cases h with
  | chain h k d => exact chain_inner (forces_inv h) (forces_inv k) d
  | sporadic l hl g hg =>
    intro v hv
    rw [arcsOf_eq_ren, supp_ren] at hv
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hv
    rw [arcsOf_eq_ren]
    exact Or.inl ((three_of_threeB (sporadic_three l hl).1 hu).ren hg)
  | sporadicRev l hl g hg =>
    intro v hv
    rw [arcsOf_eq_ren, supp_ren] at hv
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hv
    rw [arcsOf_eq_ren]
    exact Or.inl ((three_of_threeB (sporadic_three l hl).2 hu).ren (by rwa [supp_toFinset_swap]))

theorem Obstruction.robust (h : Obstruction S) : Robust S := by
  cases h with
  | chain h k d => exact ((forces_inv k).robust rfl).mono Finset.subset_union_right
  | sporadic l hl g hg =>
    rw [arcsOf_eq_ren]
    exact (robust_of_robustB (sporadic_robust l hl).1).ren hg
  | sporadicRev l hl g hg =>
    rw [arcsOf_eq_ren]
    exact (robust_of_robustB (sporadic_robust l hl).2).ren (by rwa [supp_toFinset_swap])

/-! ### at most two vertices with fewer than three neighbours; the cut -/

theorem inv_few_card (hA : Inv k A x y) :
    ∃ F : Finset V, F.card ≤ 1 ∧ ∀ v ∈ supp A, v ≠ x → v ≠ y → ¬ Three A v → v ∈ F := by
  classical
  refine ⟨(supp A).filter fun v => v ≠ x ∧ v ≠ y ∧ ¬ Three A v, Finset.card_le_one.2 fun u hu w hw => ?_,
    fun v hv p q n => Finset.mem_filter.2 ⟨hv, p, q, n⟩⟩
  rw [Finset.mem_filter] at hu hw
  exact hA.few u hu.1 w hw.1 hu.2.1 hu.2.2.1 hw.2.1 hw.2.2.1 hu.2.2.2 hw.2.2.2

theorem sporadic_three_all {l : List (Fin 8 × Fin 8)} (hl : l ∈ sporadic) {g : Fin 8 → V}
    (hg : Set.InjOn g ↑(supp l.toFinset)) : ∀ v ∈ supp (arcsOf g l), Three (arcsOf g l) v := by
  intro v hv
  rw [arcsOf_eq_ren, supp_ren] at hv
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hv
  rw [arcsOf_eq_ren]
  exact (three_of_threeB (sporadic_three l hl).1 hu).ren hg
theorem sporadic_rev_three_all {l : List (Fin 8 × Fin 8)} (hl : l ∈ sporadic) {g : Fin 8 → V}
    (hg : Set.InjOn g ↑(supp l.toFinset)) :
    ∀ v ∈ supp (arcsOf g (l.map Prod.swap)), Three (arcsOf g (l.map Prod.swap)) v := by
  intro v hv
  rw [arcsOf_eq_ren, supp_ren] at hv
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hv
  rw [arcsOf_eq_ren]
  exact (three_of_threeB (sporadic_three l hl).2 hu).ren (by rwa [supp_toFinset_swap])

/-- all vertices but at most two have three neighbours -/
theorem Obstruction.few (h : Obstruction S) : ∃ T : Finset V, T.card ≤ 2 ∧ ∀ v ∈ supp S, ¬ Three S v → v ∈ T := by
  cases h with
  | @chain A B x y h k d =>
    have hA := forces_inv h
    have hB := forces_inv k
    obtain ⟨FA, cA, mA⟩ := inv_few_card hA
    obtain ⟨FB, cB, mB⟩ := inv_few_card hB
    refine ⟨FA ∪ FB, (Finset.card_union_le _ _).trans (by omega), fun v hv nv => ?_⟩
    have vx : v ≠ x := fun e => nv (by rw [e]; exact end_three hA hB d)
    have vy : v ≠ y := fun e => nv (by rw [e]; exact end_three hA.swap hB.swap (by rw [d, Finset.pair_comm]))
    rw [supp_union, Finset.mem_union] at hv
    rcases hv with hv | hv
    · exact Finset.mem_union_left _ (mA v hv vx vy fun t => nv (t.mono Finset.subset_union_left))
    · exact Finset.mem_union_right _ (mB v hv vx vy fun t => nv (t.mono Finset.subset_union_right))
  | sporadic l hl g hg => exact ⟨∅, by simp, fun v hv nv => absurd (sporadic_three_all hl hg v hv) nv⟩
  | sporadicRev l hl g hg => exact ⟨∅, by simp, fun v hv nv => absurd (sporadic_rev_three_all hl hg v hv) nv⟩

/-- a member of the list inside a subcubic graph is attached by at most two arcs -/
theorem Obstruction.cut_le (h : Obstruction S) (sub : S ⊆ A) (dA : Subcubic A) (o : Oriented A) :
    (cut A (supp S)).card ≤ 2 := by
  have key : ∀ v ∈ supp S, (nbs A v \ supp S).card + (nbs S v).card ≤ 3 := by
    intro v _
    have d1 : Disjoint (nbs A v \ supp S) (nbs S v) :=
      Finset.disjoint_left.2 fun w h1 h2 => (Finset.mem_sdiff.1 h1).2 (mem_nbs.1 h2).right_mem
    rw [← Finset.card_union_of_disjoint d1]
    calc _ ≤ (nbs A v).card := Finset.card_le_card (Finset.union_subset Finset.sdiff_subset
            fun w hw => mem_nbs.2 ((mem_nbs.1 hw).mono sub))
      _ = deg A v := (deg_eq_card_nbs o v).symm
      _ ≤ 3 := dA v
  have three : ∀ v, Three S v → 3 ≤ (nbs S v).card := by
    rintro v ⟨p, q, r, pq, pr, qr, h1, h2, h3⟩
    have hs : ({p, q, r} : Finset V) ⊆ nbs S v := by
      intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl <;> exact mem_nbs.2 ‹_›
    calc 3 = ({p, q, r} : Finset V).card := (Finset.card_eq_three.2 ⟨p, q, r, pq, pr, qr, rfl⟩).symm
      _ ≤ _ := Finset.card_le_card hs
  have two : ∀ v, OnCyc S v → 2 ≤ (nbs S v).card := by
    rintro v ⟨a, a', _, _, aa, _, _, _, h1, h2, _⟩
    have hs : ({a, a'} : Finset V) ⊆ nbs S v := by
      intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl <;> exact mem_nbs.2 ‹_›
    calc 2 = ({a, a'} : Finset V).card := (Finset.card_eq_two.2 ⟨a, a', aa, rfl⟩).symm
      _ ≤ _ := Finset.card_le_card hs
  have le1 : ∀ v ∈ supp S, (nbs A v \ supp S).card ≤ 1 := fun v hv => by
    have := key v hv
    rcases h.inner v hv with t | t
    · have := three v t; omega
    · have := two v t; omega
  have le0 : ∀ v ∈ supp S, Three S v → (nbs A v \ supp S).card = 0 := fun v hv t => by
    have := key v hv; have := three v t; omega
  obtain ⟨T, hT, mT⟩ := h.few
  rw [card_cut_eq_sum o]
  calc ∑ v ∈ supp S, (nbs A v \ supp S).card ≤ ∑ v ∈ supp S, if v ∈ T then 1 else 0 :=
        Finset.sum_le_sum fun v hv => by
          by_cases m : v ∈ T
          · simp only [m, ↓reduceIte]; exact le1 v hv
          · simp only [m, ↓reduceIte]; exact (le0 v hv (by by_contra n; exact m (mT v hv n))).le
    _ = ((supp S).filter (· ∈ T)).card := (Finset.card_filter _ _).symm
    _ ≤ T.card := Finset.card_le_card fun v hv => (Finset.mem_filter.1 hv).2
    _ ≤ 2 := hT

end Chain

theorem obstructionCut : Stmt.ObstructionCut := fun S _ h sub d o => Obstruction.cut_le (S := S) h sub d o
theorem obstructionInner : Stmt.ObstructionInner := fun S h => Obstruction.inner (S := S) h
theorem obstructionRobust : Stmt.ObstructionRobust := fun S h => Obstruction.robust (S := S) h

end Seven
