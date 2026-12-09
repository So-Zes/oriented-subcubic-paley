module

public import Draft.Core.CapJoinGate
public import Draft.Core.TightGateShapes

@[expose] public section

/-! # Reducing every actual gate to the elementary tables or the two end tables

The finite elementary family contains the single-piece chains and the
biclique. For a pair of end caps, the two universal join certificates
are applied directly to the physical labels on the cluster.
-/

namespace Seven.LegCut

open Finset InducedClusters SquareChain

variable {G : ArcPin.ArcSet} {K : Finset ℕ} {u w : ℕ} {mid : List ℕ} {br : Option (ℕ × ℕ)}
    {legs : TreeLegs G K u w mid br} {girth : Girth5 G} {sel : (legs.runIndex girth).Selection}
variable (T : MoveCatalog G K (sites sel) (arms sel)) (ctx : TreeContext G K) (d : Subcubic G)
  (clean : NoGoodRun G K) (hK : K ⊆ supp G) (oH : Oriented T.family.graph) (dH : Subcubic T.family.graph)
  (same : SameSupport T.family.graph)
local notation "R" => reduction T ctx d clean hK oH dH same

def ElementaryGates : Prop := ∀ i : Index T.family.graph, (R).Violation i →
  ((∃ B : BicliqueFrame (cluster i), B.sites=InducedClusters.sites i) ∨
    ∃ S ⊆ cluster i, Obstruction S ∧ SmallChain S ∧
    (∀ A ⊆ cluster i, Obstruction A → A=S) ∧ (cluster i=S ∨ ∃ e, e ∉ S ∧ cluster i=insert e S)) →
    T.family.GateRow ctx.oriented clean (cluster i)

theorem cluster_gates {n : ℕ} (h : CoreFailure n G) (s : Stmt.ObstructionTheorem)
    (noMap : Stmt.ObstructionNoMap) (attach : ObstructionAttachment) (tips : ObstructionTipSquare)
    (pivot : BetaPivot) (sep : NoSharedPentagon G) (openRows : EndGate.OpenJoins) (closedRows : EndGate.Necklaces)
    (small : ElementaryGates T ctx d clean hK oH dH same) : (R).GateCases := by
  intro i v
  apply MoveFamily.GateRow.place T.family ctx.oriented clean (cluster i) girth (subset i)
  rcases tight_shapes T ctx d clean hK oH dH same h s noMap attach tips pivot sep i v with
    biclique | ⟨S,sub,bad,unique,closed,easy | ⟨_,_,_,_,tight⟩⟩
  · exact small i v (Or.inl biclique)
  · exact small i v (Or.inr ⟨S,sub,bad,easy,unique,closed⟩)
  · have test := pin_test T ctx d clean hK oH dH same h s pivot i sub (fun A a b => (unique A a b).ge)
    obtain ⟨J,shape⟩ := CapJoin.labelled T.family sub (head sel) tight ctx.oriented d oH dH girth sep test
    have contacts (m : LegMove) (hm : m ∈ T.family.moves) := cap_contacts T (sub.trans (subset i)) m hm
    rcases closed with eq | ⟨e,fresh,eq⟩
    · exact J.open_gate T.family ctx.oriented clean i shape openRows eq d oH dH girth contacts
    · obtain ⟨A,a,b,span⟩ := site_witness i
      have inc : A ⊆ cluster i := fun _ p => mem_inside.2 ⟨a p,span ▸ fst_mem_supp p,span ▸ snd_mem_supp p⟩
      have support_eq : supp (cluster i)=supp S := by rw [support i,←span,unique A inc b]
      exact J.necklace_gate T.family ctx.oriented clean i shape closedRows fresh eq support_eq d oH dH girth contacts

end Seven.LegCut
