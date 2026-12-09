module

public import Draft.Core.CommonPort
public import Draft.Core.SquareChart

@[expose] public section

/-!
# A reducible orientation at an interior alternating square

At an alternating square with opposite spoke directions on both pairs
of opposite vertices, one direction of the request between boundary
vertices 0 and 2 always suffices. If these two have a common exterior
neighbour, the one-arc request is available in either direction.
-/

namespace Seven
open SquareMasks

namespace InnerSquare

def alternating (o : Fin 256) : Prop :=
  (o.val % 16 = 5 ∨ o.val % 16 = 10) ∧
    o.val.testBit 4 ≠ o.val.testBit 6 ∧ o.val.testBit 5 ≠ o.val.testBit 7

instance (o : Fin 256) : Decidable (alternating o) := by
  unfold alternating
  infer_instance

private def accepts (o : Fin 256) (i j : Fin 4) : Bool :=
  let r : Strategy := .arc i j
  Nat.beq (r.mask &&& squareMask o.val) r.mask

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem check : ∀ o : Fin 256, alternating o → (accepts o 0 2 || accepts o 2 0) = true := by
  decide +kernel

private theorem accepted {o : Fin 256} {i j : Fin 4} {b : Labels} (h : accepts o i j = true)
    (given : paley (b i) (b j)) : ∃ a, Fits o.val a b :=
  (Strategy.arc i j).extends_of_check (Nat.eq_of_beq_eq_true h) given

theorem maps {G : Finset (ℕ × ℕ)} {n : ℕ} {c s : Fin 4 ↪ ℕ} {o : Fin 256}
    (chart : SquareChart G c s o) (failure : CoreFailure n G) (smaller : Stmt.ObstructionTheorem)
    (sound : Stmt.ObstructionNoMap) (orient : alternating o) {w : ℕ}
    (left : Nb (del G (squareVertices c)) (s 0) w) (right : Nb (del G (squareVertices c)) (s 2) w) : Maps G := by
  have large : 2 ≤ (squareVertices c).card := by simp [squareVertices]
  have chosen := check o orient
  simp only [Bool.or_eq_true] at chosen
  rcases chosen with fwd | back
  · obtain ⟨f,old,arc⟩ := failure.arc_of_common smaller sound chart.subset large (chart.outer 0) (chart.outer 2)
      (s.injective.ne (by decide +kernel)) left right
    obtain ⟨a,fit⟩ := accepted (b := f ∘ s) fwd arc
    exact chart.maps_fit failure.graph.oriented old fit
  · obtain ⟨f,old,arc⟩ := failure.arc_of_common smaller sound chart.subset large (chart.outer 2) (chart.outer 0)
      (s.injective.ne (by decide +kernel)) right left
    obtain ⟨a,fit⟩ := accepted (b := f ∘ s) back arc
    exact chart.maps_fit failure.graph.oriented old fit

end InnerSquare
end Seven
