module

public import Draft.Core.PortTemplate

@[expose] public section

/-!
# The two theta charts in Lemma 7.1

The named vertices on the three paths are 2, 3–4 and 5–6. In the second
chart, vertex seven is the common exterior neighbour of 3 and 6. A
collision of ports forces one of the two diagonal pairs in either chart.
-/

namespace Seven.Theta

def five : PortTemplate 7 5 where
  inner := [(0,2),(2,1),(0,3),(3,4),(4,1),(0,5),(5,6),(6,1)]
  spot := ![2,3,4,5,6]
  left := ![0,0,3,0,5]
  right := ![1,4,1,6,1]

def four : PortTemplate 8 4 where
  inner := [(0,2),(2,1),(0,3),(3,4),(4,1),(0,5),(5,6),(6,1),(3,7),(6,7)]
  spot := ![2,4,5,7]
  left := ![0,3,0,3]
  right := ![1,1,6,6]

theorem five_valid : five.Valid := by
  constructor
  · constructor <;> decide +kernel
  · decide +kernel

theorem four_valid : four.Valid := by
  constructor
  · constructor <;> decide +kernel
  · decide +kernel

private def PairAt {m : ℕ} (i j a b : Fin m) :=
  (i = a ∧ j = b) ∨ (i = b ∧ j = a)

private instance {m : ℕ} (i j a b : Fin m) : Decidable (PairAt i j a b) := by
  unfold PairAt
  infer_instance

private def Near {k m} (P : PortTemplate k m) (i j : Fin m) :=
  Nb P.edges (P.spot i) (P.spot j) ∨ ∃ a, Nb P.edges (P.spot i) a ∧ Nb P.edges a (P.spot j)

private instance {k m} (P : PortTemplate k m) (i j : Fin m) : Decidable (Near P i j) := by
  unfold Near
  infer_instance

private theorem collision {k m} {P : PortTemplate k m} {G} {v : Fin k → ℕ} {p : Fin m → ℕ}
    {a b c d : Fin m} (q : P.Chart G v p) (copy : TemplateCopy P.edges G v) (girth : Girth5 G)
    (distinct : ∀ i j, i ≠ j → P.spot i ≠ P.spot j)
    (tested : ∀ i j, i = j ∨ PairAt i j a b ∨ PairAt i j c d ∨ Near P i j) :
    Function.Injective p ∨ p a = p b ∨ p c = p d := by
  by_cases ab : p a = p b
  · exact Or.inr (Or.inl ab)
  by_cases cd : p c = p d
  · exact Or.inr (Or.inr cd)
  left
  intro i j eq
  by_contra ij
  rcases tested i j with same | h | h | short
  · exact ij same
  · rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ab eq
    · exact ab eq.symm
  · rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact cd eq
    · exact cd eq.symm
  · exact q.separated copy girth (distinct i j ij) short eq

theorem five_collision {G} {v : Fin 7 → ℕ} {p : Fin 5 → ℕ} (q : five.Chart G v p)
    (copy : TemplateCopy five.edges G v) (girth : Girth5 G) :
    Function.Injective p ∨ p 1 = p 4 ∨ p 2 = p 3 :=
  collision q copy girth (by decide +kernel) (by decide +kernel)

theorem four_collision {G} {v : Fin 8 → ℕ} {p : Fin 4 → ℕ} (q : four.Chart G v p)
    (copy : TemplateCopy four.edges G v) (girth : Girth5 G) :
    Function.Injective p ∨ p 0 = p 3 ∨ p 1 = p 2 :=
  collision q copy girth (by decide +kernel) (by decide +kernel)

theorem five_apart {G} {v : Fin 7 → ℕ} {p : Fin 5 → ℕ} (q : five.Chart G v p)
    (copy : TemplateCopy five.edges G v) (girth : Girth5 G) {i j : Fin 5}
    (ij : i ≠ j) (nonDiagonal : ¬ ((i = 1 ∧ j = 4) ∨ (i = 4 ∧ j = 1) ∨
      (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2))) : p i ≠ p j := by
  have data : ∀ a b : Fin 5, (a = b ∨ ((a = 1 ∧ b = 4) ∨ (a = 4 ∧ b = 1) ∨
    (a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 2))) ∨ (five.spot a ≠ five.spot b ∧ Near five a b) := by
    decide +kernel
  rcases data i j with (same | hit) | pair
  · exact (ij same).elim
  · exact (nonDiagonal hit).elim
  · exact q.separated copy girth pair.1 pair.2

end Seven.Theta
