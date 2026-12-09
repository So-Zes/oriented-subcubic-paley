module

public import Draft.Core.ChainGateShapes
public import Draft.Core.TightCaps

@[expose] public section

/-! # The reduced input for the two-cap gate rows

A cluster outside the elementary and biclique list can occur only with
two joined E0/E1 caps. Its physical run counts and effective marks are
exact; neither joining arc carries a replacement.
-/

namespace Seven.LegCut

open Finset InducedClusters SquareChain

variable {G : ArcPin.ArcSet} {K : Finset ℕ} {u w : ℕ} {mid : List ℕ} {br : Option (ℕ × ℕ)}
    {legs : TreeLegs G K u w mid br} {girth : Girth5 G} {sel : (legs.runIndex girth).Selection}
variable (T : MoveCatalog G K (sites sel) (arms sel)) (ctx : TreeContext G K) (d : Subcubic G)
  (clean : NoGoodRun G K) (hK : K ⊆ supp G) (oH : Oriented T.family.graph) (dH : Subcubic T.family.graph)
  (same : SameSupport T.family.graph)
local notation "R" => reduction T ctx d clean hK oH dH same

theorem tight_shapes {n : ℕ} (h : CoreFailure n G) (s : Stmt.ObstructionTheorem)
    (noMap : Stmt.ObstructionNoMap) (attach : ObstructionAttachment) (tips : ObstructionTipSquare)
    (pivot : BetaPivot) (sep : NoSharedPentagon G) (i : Index T.family.graph) (v : (R).Violation i) :
    (∃ B : BicliqueFrame (cluster i), B.sites=InducedClusters.sites i) ∨
      ∃ S ⊆ cluster i, Obstruction S ∧ (∀ A ⊆ cluster i, Obstruction A → A=S) ∧
        (cluster i=S ∨ ∃ e, e ∉ S ∧ cluster i=insert e S) ∧
        (SmallChain S ∨ (∃ D b, (R).range=.fork D b ∧ (R).runCount≤2 ∧
          TightPair T.family (head sel) (cluster i) S (R).runCount)) := by
  rcases violated_shapes T ctx d clean hK oH dH same h s noMap attach tips pivot sep i v with
    biclique | ⟨S,sub,obs,unique,closed,cases'⟩
  · exact Or.inl biclique
  refine Or.inr ⟨S,sub,obs,unique,closed,?_⟩
  rcases cases' with easy | ⟨short,D,b,kind,few⟩
  · exact Or.inl easy
  right
  refine ⟨D,b,kind,few,?_⟩
  have hits : ∀ A ⊆ cluster i, Obstruction A → S ⊆ A := fun A a o => (unique A a o).ge
  have test := pin_test T ctx d clean hK oH dH same h s pivot i sub hits
  obtain ⟨eff,run⟩ := counted_in_cluster T ctx d clean hK oH dH same i sub
  have runs : (T.family.runOn S).card≤(R).runCount :=
    run.trans ((card_le_card inter_subset_right).trans (R).runs_le)
  apply short.tight sub (subset i) ctx.oriented (dH.mono (subset i)) oH girth sep test runs
  have paired : Paired S := by
    obtain ⟨L,H,a,b,x,y,r,left,right,dis,e⟩ := short
    exact ⟨L,H,a,b,x,y,r,.cap left,.cap right,dis,e⟩
  have sizes := paired_gate T ctx d clean hK oH dH same h s pivot sep i paired sub hits
  rcases v with ⟨r,e⟩ | ⟨_,e⟩ | ⟨_,_,shape,_,barred⟩ | ⟨_,_,_,cnt,sz,cover⟩ | ⟨_,_,_,cnt,sz,_,cover⟩
  · have high := sizes.2.1 r
    omega
  · have high := sizes.1
    omega
  · have s' := (R).budget
    rw [shape] at s'
    change (R).forbidden.card+(R).runCount≤6 at s'
    have f := card_le_card barred
    omega
  · rw [cover,sz] at eff
    omega
  · rw [cover,sz] at eff
    omega

end Seven.LegCut
