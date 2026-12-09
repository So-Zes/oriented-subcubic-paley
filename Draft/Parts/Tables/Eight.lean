module

@[expose] public section

/-!
# Cubic graphs of order eight without triangle

Normal form: the vertex 0 has the neighbours 1, 2, 3; the vertices 1, 2, 3 have two neighbours each among
4, 5, 6, 7 (rows `a`, `b`, `c`), and `e` are the edges inside 4, …, 7.  Every such graph that is cubic and has
no triangle is a copy of the graph `W` (8-cycle with its long diagonals) or of the cube `C`, by an explicit
permutation.  Kernel computation over all 2^18 choices, pruned by the degree conditions.
-/
namespace Seven.Tables.Eight

/-- the adjacency of the normal form -/
def nb (a4 a5 a6 a7 b4 b5 b6 b7 c4 c5 c6 c7 e45 e46 e47 e56 e57 e67 : Bool) (i j : Fin 8) : Bool :=
  ([[false, true, true, true, false, false, false, false],
    [true, false, false, false, a4, a5, a6, a7],
    [true, false, false, false, b4, b5, b6, b7],
    [true, false, false, false, c4, c5, c6, c7],
    [false, a4, b4, c4, false, e45, e46, e47],
    [false, a5, b5, c5, e45, false, e56, e57],
    [false, a6, b6, c6, e46, e56, false, e67],
    [false, a7, b7, c7, e47, e57, e67, false]].getD i.val []).getD j.val false

/-- the 8-cycle with its long diagonals -/
def W (i j : Fin 8) : Bool :=
  ([[false, true, false, false, true, false, false, true],
    [true, false, true, false, false, true, false, false],
    [false, true, false, true, false, false, true, false],
    [false, false, true, false, true, false, false, true],
    [true, false, false, true, false, true, false, false],
    [false, true, false, false, true, false, true, false],
    [false, false, true, false, false, true, false, true],
    [true, false, false, true, false, false, true, false]].getD i.val []).getD j.val false

/-- the cube, with the names of the fourth sporadic list -/
def C (i j : Fin 8) : Bool :=
  ([[false, true, true, false, true, false, false, false],
    [true, false, false, true, false, true, false, false],
    [true, false, false, true, false, false, true, false],
    [false, true, true, false, false, false, false, true],
    [true, false, false, false, false, true, true, false],
    [false, true, false, false, true, false, false, true],
    [false, false, true, false, true, false, false, true],
    [false, false, false, true, false, true, true, false]].getD i.val []).getD j.val false

/-- certificates: cube or not, and the image of each vertex -/
def certs : List (Bool × List (Fin 8)) :=
  [(true, [1, 0, 7, 2, 6, 3, 4, 5]),
   (false, [0, 2, 5, 6, 1, 7, 4, 3]),
   (false, [0, 1, 6, 5, 2, 7, 4, 3]),
   (true, [1, 0, 6, 2, 7, 3, 4, 5]),
   (false, [0, 2, 5, 7, 1, 6, 4, 3]),
   (false, [0, 1, 7, 5, 2, 6, 4, 3]),
   (false, [0, 2, 4, 6, 1, 7, 5, 3]),
   (true, [1, 0, 7, 2, 6, 3, 5, 4]),
   (false, [0, 1, 6, 4, 2, 7, 5, 3]),
   (false, [0, 2, 4, 7, 1, 6, 5, 3]),
   (true, [1, 0, 6, 2, 7, 3, 5, 4]),
   (false, [0, 1, 7, 4, 2, 6, 5, 3]),
   (false, [0, 1, 6, 5, 3, 7, 4, 2]),
   (false, [0, 1, 7, 5, 3, 6, 4, 2]),
   (false, [0, 1, 6, 4, 3, 7, 5, 2]),
   (false, [0, 1, 7, 4, 3, 6, 5, 2]),
   (true, [1, 0, 7, 2, 5, 3, 4, 6]),
   (false, [0, 1, 5, 6, 2, 7, 4, 3]),
   (false, [0, 2, 6, 5, 1, 7, 4, 3]),
   (true, [1, 0, 5, 2, 7, 3, 4, 6]),
   (false, [0, 2, 6, 7, 1, 5, 4, 3]),
   (false, [0, 1, 7, 6, 2, 5, 4, 3]),
   (false, [0, 2, 4, 5, 1, 7, 6, 3]),
   (false, [0, 1, 5, 4, 2, 7, 6, 3]),
   (true, [1, 0, 7, 2, 5, 3, 6, 4]),
   (false, [0, 1, 5, 6, 3, 7, 4, 2]),
   (false, [0, 1, 7, 6, 3, 5, 4, 2]),
   (false, [0, 1, 5, 4, 3, 7, 6, 2]),
   (false, [0, 1, 7, 4, 3, 5, 6, 2]),
   (false, [0, 2, 4, 7, 1, 5, 6, 3]),
   (true, [1, 0, 5, 2, 7, 3, 6, 4]),
   (false, [0, 1, 7, 4, 2, 5, 6, 3]),
   (true, [1, 0, 6, 2, 5, 3, 4, 7]),
   (false, [0, 1, 5, 7, 2, 6, 4, 3]),
   (false, [0, 2, 7, 5, 1, 6, 4, 3]),
   (true, [1, 0, 5, 2, 6, 3, 4, 7]),
   (false, [0, 1, 6, 7, 2, 5, 4, 3]),
   (false, [0, 2, 7, 6, 1, 5, 4, 3]),
   (false, [0, 1, 5, 7, 3, 6, 4, 2]),
   (false, [0, 1, 6, 7, 3, 5, 4, 2]),
   (false, [0, 1, 5, 4, 3, 6, 7, 2]),
   (false, [0, 1, 6, 4, 3, 5, 7, 2]),
   (false, [0, 2, 4, 5, 1, 6, 7, 3]),
   (false, [0, 1, 5, 4, 2, 6, 7, 3]),
   (true, [1, 0, 6, 2, 5, 3, 7, 4]),
   (false, [0, 2, 4, 6, 1, 5, 7, 3]),
   (false, [0, 1, 6, 4, 2, 5, 7, 3]),
   (true, [1, 0, 5, 2, 6, 3, 7, 4]),
   (false, [0, 1, 4, 6, 2, 7, 5, 3]),
   (true, [1, 0, 7, 2, 4, 3, 5, 6]),
   (false, [0, 2, 6, 4, 1, 7, 5, 3]),
   (false, [0, 1, 4, 5, 2, 7, 6, 3]),
   (false, [0, 2, 5, 4, 1, 7, 6, 3]),
   (true, [1, 0, 7, 2, 4, 3, 6, 5]),
   (false, [0, 1, 4, 6, 3, 7, 5, 2]),
   (false, [0, 1, 4, 5, 3, 7, 6, 2]),
   (false, [0, 1, 7, 6, 3, 4, 5, 2]),
   (false, [0, 1, 7, 5, 3, 4, 6, 2]),
   (true, [1, 0, 4, 2, 7, 3, 5, 6]),
   (false, [0, 2, 6, 7, 1, 4, 5, 3]),
   (false, [0, 1, 7, 6, 2, 4, 5, 3]),
   (false, [0, 2, 5, 7, 1, 4, 6, 3]),
   (true, [1, 0, 4, 2, 7, 3, 6, 5]),
   (false, [0, 1, 7, 5, 2, 4, 6, 3]),
   (false, [0, 1, 4, 7, 2, 6, 5, 3]),
   (true, [1, 0, 6, 2, 4, 3, 5, 7]),
   (false, [0, 2, 7, 4, 1, 6, 5, 3]),
   (false, [0, 1, 4, 7, 3, 6, 5, 2]),
   (false, [0, 1, 4, 5, 3, 6, 7, 2]),
   (false, [0, 1, 6, 7, 3, 4, 5, 2]),
   (false, [0, 1, 6, 5, 3, 4, 7, 2]),
   (false, [0, 1, 4, 5, 2, 6, 7, 3]),
   (false, [0, 2, 5, 4, 1, 6, 7, 3]),
   (true, [1, 0, 6, 2, 4, 3, 7, 5]),
   (true, [1, 0, 4, 2, 6, 3, 5, 7]),
   (false, [0, 1, 6, 7, 2, 4, 5, 3]),
   (false, [0, 2, 7, 6, 1, 4, 5, 3]),
   (false, [0, 2, 5, 6, 1, 4, 7, 3]),
   (false, [0, 1, 6, 5, 2, 4, 7, 3]),
   (true, [1, 0, 4, 2, 6, 3, 7, 5]),
   (false, [0, 1, 4, 7, 3, 5, 6, 2]),
   (false, [0, 1, 4, 6, 3, 5, 7, 2]),
   (false, [0, 1, 5, 7, 3, 4, 6, 2]),
   (false, [0, 1, 5, 6, 3, 4, 7, 2]),
   (false, [0, 1, 4, 7, 2, 5, 6, 3]),
   (true, [1, 0, 5, 2, 4, 3, 6, 7]),
   (false, [0, 2, 7, 4, 1, 5, 6, 3]),
   (false, [0, 1, 4, 6, 2, 5, 7, 3]),
   (false, [0, 2, 6, 4, 1, 5, 7, 3]),
   (true, [1, 0, 5, 2, 4, 3, 7, 6]),
   (false, [0, 1, 5, 7, 2, 4, 6, 3]),
   (true, [1, 0, 4, 2, 5, 3, 6, 7]),
   (false, [0, 2, 7, 5, 1, 4, 6, 3]),
   (false, [0, 1, 5, 6, 2, 4, 7, 3]),
   (false, [0, 2, 6, 5, 1, 4, 7, 3]),
   (true, [1, 0, 4, 2, 5, 3, 7, 6])]

/-- the permutation of a certificate -/
def sig (c : Bool × List (Fin 8)) (i : Fin 8) : Fin 8 := c.2.getD i.val 0

/-- two of four -/
def Two (a b c d : Bool) : Prop := a.toNat + b.toNat + c.toNat + d.toNat = 2
/-- three of six -/
def Three (a b c d e f : Bool) : Prop := a.toNat + b.toNat + c.toNat + d.toNat + e.toNat + f.toNat = 3

instance (a b c d : Bool) : Decidable (Two a b c d) := inferInstanceAs (Decidable (_ = _))
instance (a b c d e f : Bool) : Decidable (Three a b c d e f) := inferInstanceAs (Decidable (_ = _))

/-- all of the eight values -/
def all8 (p : Fin 8 → Bool) : Bool := p 0 && p 1 && p 2 && p 3 && p 4 && p 5 && p 6 && p 7
/-- one of the eight values -/
def any8 (p : Fin 8 → Bool) : Bool := p 0 || p 1 || p 2 || p 3 || p 4 || p 5 || p 6 || p 7

theorem all8_iff {p : Fin 8 → Bool} : all8 p = true ↔ ∀ i, p i = true := by
  constructor
  · intro h i
    simp only [all8, Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h
    match i with
    | ⟨0, _⟩ => exact h0
    | ⟨1, _⟩ => exact h1
    | ⟨2, _⟩ => exact h2
    | ⟨3, _⟩ => exact h3
    | ⟨4, _⟩ => exact h4
    | ⟨5, _⟩ => exact h5
    | ⟨6, _⟩ => exact h6
    | ⟨7, _⟩ => exact h7
  · intro h
    simp only [all8, h, Bool.and_self]

theorem any8_iff {p : Fin 8 → Bool} : any8 p = true ↔ ∃ i, p i = true := by
  constructor
  · intro h
    simp only [any8, Bool.or_eq_true] at h
    rcases h with ((((((h | h) | h) | h) | h) | h) | h) | h
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
    · exact ⟨2, h⟩
    · exact ⟨3, h⟩
    · exact ⟨4, h⟩
    · exact ⟨5, h⟩
    · exact ⟨6, h⟩
    · exact ⟨7, h⟩
  · rintro ⟨i, h⟩
    simp only [any8, Bool.or_eq_true]
    match i with
    | ⟨0, _⟩ => exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h))))))
    | ⟨1, _⟩ => exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))
    | ⟨2, _⟩ => exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))
    | ⟨3, _⟩ => exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))
    | ⟨4, _⟩ => exact Or.inl (Or.inl (Or.inl (Or.inr h)))
    | ⟨5, _⟩ => exact Or.inl (Or.inl (Or.inr h))
    | ⟨6, _⟩ => exact Or.inl (Or.inr h)
    | ⟨7, _⟩ => exact Or.inr h

/-- the triples that can be triangles in the normal form -/
def triples : List (Fin 8 × Fin 8 × Fin 8) := [(1, 4, 5), (1, 4, 6), (1, 4, 7), (1, 5, 6), (1, 5, 7), (1, 6, 7), (2, 4, 5), (2, 4, 6), (2, 4, 7), (2, 5, 6), (2, 5, 7), (2, 6, 7), (3, 4, 5), (3, 4, 6), (3, 4, 7), (3, 5, 6), (3, 5, 7), (3, 6, 7), (4, 5, 6), (4, 5, 7), (4, 6, 7), (5, 6, 7)]

/-- no triangle -/
def triFree (B : Fin 8 → Fin 8 → Bool) : Bool := triples.all fun t => !(B t.1 t.2.1 && B t.2.1 t.2.2 && B t.1 t.2.2)

/-- the model graph of a certificate -/
def model (c : Bool × List (Fin 8)) (i j : Fin 8) : Bool := if c.1 then C i j else W i j

/-- the permutation of `c` maps the model onto `B` -/
def iso (B : Fin 8 → Fin 8 → Bool) (c : Bool × List (Fin 8)) : Bool :=
  (all8 fun i => all8 fun j => B (sig c i) (sig c j) == model c i j) && all8 fun i => any8 fun a => sig c a == i

theorem classify : ∀ a4 a5 a6 a7 : Bool, Two a4 a5 a6 a7 → ∀ b4 b5 b6 b7 : Bool, Two b4 b5 b6 b7 →
    ∀ c4 c5 c6 c7 : Bool, Two c4 c5 c6 c7 → ∀ e45 e46 e47 e56 e57 e67 : Bool,
    Three a4 b4 c4 e45 e46 e47 → Three a5 b5 c5 e45 e56 e57 → Three a6 b6 c6 e46 e56 e67 →
    Three a7 b7 c7 e47 e57 e67 → triFree (nb a4 a5 a6 a7 b4 b5 b6 b7 c4 c5 c6 c7 e45 e46 e47 e56 e57 e67) = true →
    certs.any (iso (nb a4 a5 a6 a7 b4 b5 b6 b7 c4 c5 c6 c7 e45 e46 e47 e56 e57 e67)) = true := by
  decide +kernel

theorem triFree_of {B : Fin 8 → Fin 8 → Bool} (h : ∀ i j l, B i j = true → B j l = true → B i l = false) :
    triFree B = true := by
  unfold triFree
  rw [List.all_eq_true]
  intro t _
  cases e1 : B t.1 t.2.1
  · simp
  cases e2 : B t.2.1 t.2.2
  · simp
  simp [h _ _ _ e1 e2]

theorem iso_spec {B : Fin 8 → Fin 8 → Bool} {c : Bool × List (Fin 8)} (h : iso B c = true) :
    (∀ i j, B (sig c i) (sig c j) = model c i j) ∧ ∀ i, ∃ a, sig c a = i := by
  simp only [iso, Bool.and_eq_true] at h
  refine ⟨fun i j => ?_, fun i => ?_⟩
  · exact beq_iff_eq.1 (all8_iff.1 (all8_iff.1 h.1 i) j)
  · obtain ⟨a, e⟩ := any8_iff.1 (all8_iff.1 h.2 i)
    exact ⟨a, beq_iff_eq.1 e⟩

end Seven.Tables.Eight
