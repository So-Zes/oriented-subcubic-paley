module

public import Draft.Lemmas.L25_CubicShore

@[expose] public section

/-!
# Basic definitions (interface file, frozen)

An oriented graph is its finite set of arcs on names of any type; nothing else is stored.
The order of the graph is `(supp A).card`.  This file is shared by all modules: do not edit it.
-/
namespace Seven

section Def
variable {V W : Type*} [DecidableEq V] [DecidableEq W]

/-- the vertices that meet an arc -/
def supp (A : Finset (V × V)) : Finset V := A.image Prod.fst ∪ A.image Prod.snd
/-- neither loops nor opposite arcs -/
def Oriented (A : Finset (V × V)) : Prop := ∀ u v, (u, v) ∈ A → (v, u) ∉ A
def deg (A : Finset (V × V)) (v : V) : ℕ := (A.filter fun e => e.1 = v).card + (A.filter fun e => e.2 = v).card
def Subcubic (A : Finset (V × V)) : Prop := ∀ v, deg A v ≤ 3
/-- delete a set of vertices -/
def del (A : Finset (V × V)) (X : Finset V) : Finset (V × V) := A.filter fun e => e.1 ∉ X ∧ e.2 ∉ X
/-- arcs with exactly one end in X -/
def cut (A : Finset (V × V)) (X : Finset V) : Finset (V × V) := A.filter fun e => ¬(e.1 ∈ X ↔ e.2 ∈ X)
def QMap (A : Finset (V × V)) (f : V → Fin 7) : Prop := ∀ e ∈ A, paley (f e.1) (f e.2)
def Maps (A : Finset (V × V)) : Prop := ∃ f : V → Fin 7, QMap A f
def arcsOf (g : W → V) (l : List (W × W)) : Finset (V × V) := (l.map fun e => (g e.1, g e.2)).toFinset

/-- the four arcs from {a,a'} to {b,b'} (or back) -/
def square (s : Bool) (a a' b b' : V) : Finset (V × V) :=
  if s then {(a,b),(a,b'),(a',b),(a',b')} else {(b,a),(b',a),(b,a'),(b',a')}

/-- `Forces false A x y`: every map gives x, y different labels.  `Forces true A x y`: equal labels. -/
inductive Forces : Bool → Finset (V × V) → V → V → Prop
  | alpha {x y} (h : x ≠ y) : Forces false {(x,y)} x y
  | beta {x y z} (h : [x,y,z].Nodup) : Forces false {(x,z),(z,y)} x y
  | gamma {x y s t} (h : [x,y,s,t].Nodup) : Forces true {(s,x),(s,y),(x,t),(y,t),(s,t)} x y
  | square (s : Bool) {A a a' b b'} (h : Forces false A a a') (hb : b ∉ supp A) (hb' : b' ∉ supp A) (hn : b ≠ b') :
      Forces true (A ∪ square s a a' b b') b b'
  | join {A x x' y y'} (h : Forces true A x x') (hy : y ∉ supp A) (hy' : y' ∉ supp A) (hn : y ≠ y') :
      Forces false (A ∪ {(x,y),(y',x')}) y y'
  | swap {k A x y} (h : Forces k A x y) : Forces k A y x

/-- one prism class, its partner, the cubic graph with two triangles of order 8, and the cube (up to reversal) -/
def sporadic : List (List (Fin 8 × Fin 8)) :=
  [[(0,1),(1,2),(0,2),(4,3),(5,4),(5,3),(3,0),(4,1),(5,2)],
   [(1,0),(1,2),(2,0),(3,4),(5,4),(5,3),(0,3),(4,1),(5,2)],
   [(1,0),(2,0),(2,1),(5,6),(5,7),(6,7),(3,0),(1,4),(4,3),(6,3),(7,4),(5,2)],
   [(1,0),(0,2),(0,4),(1,3),(5,1),(2,3),(6,2),(7,3),(4,5),(6,4),(7,5),(7,6)]]

/-- the members of the list of minimal obstructions, on given vertices (the two prisms use only the names 0-5,
so `g` has to be injective only on the names that occur) -/
inductive Obstruction : Finset (V × V) → Prop
  | chain {A B x y} (h : Forces false A x y) (k : Forces true B x y) (d : supp A ∩ supp B = {x, y}) :
      Obstruction (A ∪ B)
  | sporadic (l) (hl : l ∈ sporadic) (g : Fin 8 → V) (hg : Set.InjOn g ↑(supp l.toFinset)) :
      Obstruction (arcsOf g l)
  | sporadicRev (l) (hl : l ∈ sporadic) (g : Fin 8 → V) (hg : Set.InjOn g ↑(supp l.toFinset)) :
      Obstruction (arcsOf g (l.map Prod.swap))

/-- cubic, and only trivial edge cuts have fewer than four edges -/
structure C4C (A : Finset (V × V)) : Prop where
  oriented : Oriented A
  cubic : ∀ v ∈ supp A, deg A v = 3
  three : ∀ X ⊂ supp A, X.Nonempty → 3 ≤ (cut A X).card
  four : ∀ X ⊆ supp A, 2 ≤ X.card → X.card + 2 ≤ (supp A).card → 4 ≤ (cut A X).card
end Def


def Nb {V : Type*} (A : Finset (V × V)) (u v : V) : Prop := (u, v) ∈ A ∨ (v, u) ∈ A
/-- no cycle of length three or four -/
structure Girth5 {V : Type*} (A : Finset (V × V)) : Prop where
  three : ∀ a b c, Nb A a b → Nb A b c → ¬ Nb A a c
  four : ∀ a b c d, a ≠ c → b ≠ d → Nb A a b → Nb A b c → Nb A c d → ¬ Nb A d a

/-- the arcs from v to its neighbours other than u have the same sense -/
def Blocks (A : Finset (ℕ × ℕ)) (v u : ℕ) : Prop :=
  Nb A v u ∧ ((∀ w, w ≠ u → Nb A v w → (v, w) ∈ A) ∨ (∀ w, w ≠ u → Nb A v w → (w, v) ∈ A))

/-- CORE (below order n): every cyclically four-edge-connected cubic orientation of order more than eight has a map. -/
def Core (n : ℕ) : Prop := ∀ A : Finset (ℕ × ℕ), C4C A → 8 < (supp A).card → (supp A).card < n → Maps A

/-- source or sink of degree three (stated for neighbours) -/
def Pure (A : Finset (ℕ × ℕ)) (v : ℕ) : Prop :=
  (∀ w, Nb A v w → (v, w) ∈ A) ∨ (∀ w, Nb A v w → (w, v) ∈ A)

/-- the second seven-tournament: A0 A1 A2 B0 B1 B2 z -/
def second (a b : Fin 7) : Prop := (a, b) ∈
  [(0,1),(1,2),(2,0),(3,5),(5,4),(4,3),(0,3),(1,4),(2,5),(3,1),(3,2),(4,0),(4,2),(5,0),(5,1),
   (3,6),(4,6),(5,6),(6,0),(6,1),((6,2) : Fin 7 × Fin 7)]

theorem second_tournament : LabelTournament second := by
  unfold LabelTournament IsAsymmetric second
  constructor
  · intro u; fin_cases u <;> intro v <;> fin_cases v <;> decide
  · intro u; fin_cases u <;> intro v <;> fin_cases v <;> decide

/-- every nontrivial edge cut has at least three edges -/
def ThreeConnected {n : ℕ} (D : Fin n → Fin n → Prop) : Prop :=
  ∀ s : Finset (Fin n), s ⊂ Finset.univ → s.Nonempty → 3 ≤ (crossingEdges (relationArcs D) s).length

/-- two vertices with three common neighbours -/
def HasK23 {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ u v a b c, u ≠ v ∧ [a, b, c].Nodup ∧ G.Adj u a ∧ G.Adj u b ∧ G.Adj u c ∧ G.Adj v a ∧ G.Adj v b ∧ G.Adj v c

/-- a map to a tournament is a directed labelling -/
theorem directed_of_tournament {n : ℕ} (D : Fin n → Fin n → Prop) (T : Fin 7 → Fin 7 → Prop) (h : LabelTournament T)
    (f : Fin n → Fin 7) (m : ∀ u v, D u v → T (f u) (f v)) : IsDirectedLabelling D f := by
  constructor
  · intro u v e c
    have := m u v e
    rw [c] at this
    exact h.1 _ _ this this
  · intro u v x y e e' c c'
    have a := m u v e
    have b := m x y e'
    rw [c, c'] at a
    exact h.1 _ _ a b

/-- the easy direction, proved as a test of the definition -/
theorem forces_sound {V : Type*} [DecidableEq V] (f : V → Fin 7) {k A} {x y : V} (h : Forces k A x y) :
    QMap A f → if k then f x = f y else f x ≠ f y := by
  have q1o : ∀ a b : Fin 7, a ≠ b → ∀ c, paley a c → paley b c → ∀ d, paley a d → paley b d → c = d := by
    unfold paley; decide +kernel
  have q1i : ∀ a b : Fin 7, a ≠ b → ∀ c, paley c a → paley c b → ∀ d, paley d a → paley d b → c = d := by
    unfold paley; decide +kernel
  have q2 : ∀ a b : Fin 7, paley a b → a ≠ b := by unfold paley; decide +kernel
  have q3 : ∀ a b : Fin 7, paley a b → ∀ c, paley b c → a ≠ c := by unfold paley; decide +kernel
  have q4 : ∀ s t x : Fin 7, paley s t → paley s x → paley x t → x = s + 4 * (t - s) := by
    unfold paley; decide +kernel
  induction h with
  | @alpha x y h => intro m; simpa using q2 _ _ (m (x, y) (by simp))
  | @beta x y z h => intro m; simpa using q3 _ _ (m (x, z) (by simp)) _ (m (z, y) (by simp))
  | @gamma x y s t h =>
    intro m
    have u := q4 _ _ _ (m (s,t) (by simp)) (m (s,x) (by simp)) (m (x,t) (by simp))
    have w := q4 _ _ _ (m (s,t) (by simp)) (m (s,y) (by simp)) (m (y,t) (by simp))
    simpa using u.trans w.symm
  | @square s A a a' b b' h _ _ _ ih =>
    intro m
    have d : f a ≠ f a' := by simpa using ih fun e he => m e (by simp [he])
    cases s
    · exact q1i _ _ d _ (m (b,a) (by simp [square])) (m (b,a') (by simp [square])) _
        (m (b',a) (by simp [square])) (m (b',a') (by simp [square]))
    · exact q1o _ _ d _ (m (a,b) (by simp [square])) (m (a',b) (by simp [square])) _
        (m (a,b') (by simp [square])) (m (a',b') (by simp [square]))
  | @join A x x' y y' h _ _ _ ih =>
    intro m
    have d : f x = f x' := by simpa using ih fun e he => m e (by simp [he])
    have u := m (x,y) (by simp)
    have w := m (y',x') (by simp)
    simp only [← d] at w
    simpa using (q3 _ _ w _ u).symm
  | @swap k A x y h ih => intro m; have := ih m; cases k <;> simp_all [eq_comm]

/-- no obstruction has a map: chains -/
theorem chain_no_map {V : Type*} [DecidableEq V] {A B : Finset (V × V)} {x y : V}
    (h : Forces false A x y) (k : Forces true B x y) : ¬ Maps (A ∪ B) := by
  rintro ⟨f, m⟩
  have a := forces_sound f h fun e he => m e (by simp [he])
  have b := forces_sound f k fun e he => m e (by simp [he])
  simp at a b; exact a b


end Seven
