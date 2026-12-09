module

public import Draft.Core.DoubleChain
public import Draft.Core.FourPoleCompletion
public import Draft.Core.SignedTree
public import Draft.Core.SquareSpikes
public import Draft.Core.GrownSquare

@[expose] public section

/-!
# Using the four-port surgeries with a prescribed port order

Both the initial square and the enlarged square have the same four-cut
and degree data. A permutation records the order used by an inequality
pair or tree, and the word alternative keeps that order at the two ends.
-/

namespace Seven
open SquareMasks SquareChain

structure FourFrame (G : Finset (ℕ × ℕ)) (X : Finset ℕ) (t : Fin 4 ↪ ℕ) : Prop where
  subset : X ⊆ supp G
  large : 3 ≤ X.card
  room : X.card + 3 ≤ (supp G).card
  four : (cut G X).card = 4
  outer : ∀ i, OuterAt G X (t i)

theorem SquareChart.frame {n G c s o} (m : SquareChart G c s o) (h : CoreFailure n G) :
    FourFrame G (squareVertices c) s := by
  have size : (squareVertices c).card = 4 := by simp [squareVertices]
  have ten := h.ten
  have order := h.order
  exact ⟨m.subset,by omega,by omega,h.graph.square_cut (by omega) c m.edge,m.outer⟩

theorem GrownSquare.frame {n G c s t o i j x y} (m : GrownSquare G c s t o i j x y) (h : CoreFailure n G) :
    FourFrame G (SquareGrow.shore c s i j) t := by
  have ten := h.ten
  have order := h.order
  obtain ⟨sub,size,cut⟩ := m.data h.graph (by omega)
  exact ⟨sub,by omega,by omega,cut,m.outer⟩

namespace FourFrame

variable {G : Finset (ℕ × ℕ)} {X : Finset ℕ} {t : Fin 4 ↪ ℕ} {n : ℕ}

private theorem indices : ∀ i j k l : Fin 4, [i,j,k,l].Nodup →
    (∀ a b : Fin 4, ![i,j,k,l] a = ![i,j,k,l] b → a=b) ∧
      ∀ z : Fin 4, ∃ a : Fin 4, ![i,j,k,l] a=z := by decide +kernel

noncomputable def perm {i j k l : Fin 4} (distinct : [i,j,k,l].Nodup) : Equiv.Perm (Fin 4) :=
  Equiv.ofBijective ![i,j,k,l] ⟨fun a b => (indices i j k l distinct).1 a b,(indices i j k l distinct).2⟩

private noncomputable def swapEnds : Equiv.Perm (Fin 4) := perm (i:=2) (j:=3) (k:=0) (l:=1) (by decide +kernel)

/-- An actual word on the four given exterior names in some order. -/
def HasWord (A : Finset (ℕ × ℕ)) (t : Fin 4 ↪ ℕ) : Prop :=
  ∃ (k : Fin 7) (π : Equiv.Perm (Fin 4)), Word k A (t (π 0)) (t (π 1)) (t (π 2)) (t (π 3))

theorem two_inequalities (m : FourFrame G X t) (failure : CoreFailure n G)
    (smaller : Stmt.ObstructionTheorem) (sound : Stmt.ObstructionNoMap) (pivot : BetaPivot)
    {i j k l : Fin 4} (distinct : [i,j,k,l].Nodup) :
    (∃ f, QMap (del G X) f ∧ f (t i) ≠ f (t j) ∧ f (t k) ≠ f (t l)) ∨ HasWord (del G X) t := by
  let π := perm distinct
  obtain ⟨P,eq⟩ := exists_doublePatch (π.toEmbedding.trans t) (fun v => m.outer (π v))
  rcases P.maps_or_word failure smaller sound pivot m.subset m.large m.room m.four with good | ⟨r,word⟩
  · rw [eq] at good
    exact Or.inl good
  · rw [eq] at word
    exact Or.inr ⟨r,swapEnds.trans π,word⟩

/-- The only remaining signed tree case is the corresponding cubic
completion, with its precise order of the four spokes. -/
theorem tree (m : FourFrame G X t) (failure : CoreFailure n G)
    (smaller : Stmt.ObstructionTheorem) (sound : Stmt.ObstructionNoMap) (bound : ObstructionAttachment)
    {i j k l : Fin 4} (distinct : [i,j,k,l].Nodup) (o : Fin 32) :
    (∃ f, QMap (del G X) f ∧ (Strategy.tree i j k l o).Realizes (f ∘ t)) ∨
      ∃ P : DoublePatch G X, P.ends = (perm distinct).toEmbedding.trans t ∧ ClosedCompletion (P.tree o) := by
  let π := perm distinct
  obtain ⟨P,eq⟩ := exists_doublePatch (π.toEmbedding.trans t) fun v => m.outer (π v)
  have closure := P.tree_closure o failure.graph m.subset (by have := m.large; omega) m.room m.four
  have card := Finset.card_sdiff_add_card_eq_card m.subset
  have room := m.room
  rcases closure.maps_or_completion failure smaller sound bound m.subset m.large (by omega) m.four with ⟨f,map⟩ | bad
  · have read := P.tree_read o map
    rw [eq] at read
    exact Or.inl ⟨f,read⟩
  · exact Or.inr ⟨P,eq,bad⟩

end FourFrame

set_option maxRecDepth 16000 in
theorem SquareChart.two_inequalities {n G c s o} (m : SquareChart G c s o) (h : CoreFailure n G)
    (smaller : Stmt.ObstructionTheorem) (sound : Stmt.ObstructionNoMap) (pivot : BetaPivot)
    {i j k l : Fin 4} (row : strategy o = .twoUnequal i j k l) : Maps G := by
  have distinct : [i,j,k,l].Nodup := by simpa [row,Strategy.Legal] using strategy_legal o
  rcases (m.frame h).two_inequalities h smaller sound pivot distinct with ⟨f,map,bounds⟩ | ⟨k,π,word⟩
  · exact m.maps h.graph.oriented map (row ▸ bounds)
  · exact m.word_maps h π word

end Seven
