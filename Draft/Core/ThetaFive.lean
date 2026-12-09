module

public import Draft.Core.ThetaGeometry
public import Draft.Core.ThetaFiveTable
public import Draft.Core.ThetaBackups

@[expose] public section

/-! # Exclusion of the seven-vertex theta in a least failure -/

namespace Seven.Theta
open NamedQuery FiveMasks

attribute [local irreducible] selected

set_option maxRecDepth 12000 in
theorem named_rows : NamedRows := by
  intro s t u
  refine ⟨strategy (selected s t u),?_,?_,?_⟩
  · exact legalCheck_sound ban 7 ∅ (strategy (selected s t u)) (legal (selected s t u))
  · intro b colours
    exact real_fits (p := strategy (selected s t u)) (lib := LimbMasks.library) (s := s) (t := t) (u := u)
      (coverage s t u) colours
  · rcases simple_regular s t u with bad | simple
    · exact Or.inr (backup bad)
    · exact Or.inl ((chosen (selected s t u)).single simple)

theorem no_theta {n G} (h : CoreFailure n G) (theoremS : Stmt.ObstructionTheorem)
    (tips : ObstructionTipSquare) (girth : Girth5 G) : ∀ v, ¬ TemplateCopy five.edges G v :=
  no_theta_of_rows named_rows h theoremS tips girth

end Seven.Theta
