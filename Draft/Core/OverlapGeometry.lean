module

public import Draft.Core.SevenBits
public import Draft.Core.PentagonCharts
public import Draft.Core.OverlapLayout5
public import Draft.Core.OverlapLayout6

@[expose] public section

/-!
# Mapping the union of two pentagons sharing an edge

Orient the common edge positively by exchanging the two hubs if necessary.
Different ports use the six-port layout. When the two midpoint ports
coincide, their single physical name uses the five-port layout.
-/

namespace Seven.PentagonUnion
open Overlap NamedQuery

private def flipHub : Fin 8 → Fin 8 := ![1,0,4,3,2,7,6,5]

private theorem positive {G : Finset (ℕ × ℕ)} {v : Fin 8 → ℕ} (copy : TemplateCopy six.edges G v) :
    ∃ v, TemplateCopy six.edges G v ∧ (v 0,v 1) ∈ G := by
  rcases copy.nb (by decide +kernel : Nb six.edges 0 1) with arc | back
  · exact ⟨v,copy,arc⟩
  · have inj : ∀ i j, flipHub i = flipHub j → i = j := by decide +kernel
    have edge : ∀ e ∈ six.edges, Nb six.edges (flipHub e.1) (flipHub e.2) := by decide +kernel
    exact ⟨v ∘ flipHub,⟨fun {_ _} h => inj _ _ (copy.1 h),fun e he => copy.nb (edge e he)⟩,back⟩

/-- A certified strategy for both signed paths and every admitted boundary. -/
def StrategyRows {r : ℕ} (lib : ThreeLimb.Library) (layout : Layout r) : Prop :=
  ∀ s t : Fin 128, ∃ a : Checked layout palette, a.allowed &&& Overlap.ext lib s t = a.allowed

variable (lib : ThreeLimb.Library) (fiveRows : StrategyRows lib Slots5.layout)
    (sixRows : StrategyRows lib Slots6.layout)
include fiveRows sixRows

private theorem realize {G n} (h : CoreFailure n G) (sTheorem : Stmt.ObstructionTheorem)
    (tips : ObstructionTipSquare) (girth : Girth5 G) (theta : NoTheta G) {v : Fin 8 → ℕ} {p : Fin 6 → ℕ}
    (copy : TemplateCopy six.edges G v) (q : six.Chart G v p) (s t : Fin 128) :
    ∃ f, QMap (del G (range v)) f ∧ ∃ a, Overlap.Fits s t a (f ∘ p) := by
  have solve {r : ℕ} (l : Layout r) (choice : Checked l palette) (ports : Fin r → ℕ)
      (place : ports ∘ l.slot = p) (inj : Function.Injective ports)
      (cov : choice.allowed &&& Overlap.ext lib s t = choice.allowed) :
      ∃ f, QMap (del G (range v)) f ∧ ∃ a, Overlap.Fits s t a (f ∘ p) := by
    have chart : six.Chart G v (ports ∘ l.slot) := place ▸ q
    obtain ⟨f,hf,ok⟩ := choice.realize h sTheorem tips girth theta copy chart inj
    obtain ⟨a,fit⟩ := choice.extends lib cov ok
    exact ⟨f,hf,a,place ▸ fit⟩
  rcases six_ports copy q h.graph girth theta with injective | middle
  · obtain ⟨choice,coverage⟩ := sixRows s t
    apply solve Slots6.layout choice p _ injective coverage
    funext i
    fin_cases i <;> rfl
  · let names := p ∘ Slots5.rep
    have place : names ∘ Slots5.layout.slot = p := by
      funext i
      fin_cases i <;> first | rfl | exact middle
    have inj : Function.Injective names := by
      intro i j e
      have alt := only_midpoints copy q h.graph girth theta e
      exact (by decide +kernel : ∀ i j, Slots5.rep i = Slots5.rep j ∨
        (Slots5.rep i = 1 ∧ Slots5.rep j = 4) ∨ (Slots5.rep i = 4 ∧ Slots5.rep j = 1) → i = j) i j alt
    obtain ⟨choice,coverage⟩ := fiveRows s t
    exact solve Slots5.layout choice names place inj coverage

theorem maps {G n} (h : CoreFailure n G) (sTheorem : Stmt.ObstructionTheorem)
    (tips : ObstructionTipSquare) (girth : Girth5 G) (theta : NoTheta G) {u : Fin 8 → ℕ}
    (patch : TemplateCopy six.edges G u) : Maps G := by
  obtain ⟨v,copy,forward⟩ := positive patch
  obtain ⟨p,chart⟩ := six_chart copy h.graph girth theta
  obtain ⟨s,s₀,s₁,s₂,s₃,s₄,s₅,s₆⟩ := seven_bits (dir G (v 0) (v 2)) (dir G (v 2) (v 3))
    (dir G (v 3) (v 4)) (dir G (v 4) (v 1)) (dir G (v 2) (p 0)) (dir G (v 3) (p 1)) (dir G (v 4) (p 2))
  obtain ⟨t,t₀,t₁,t₂,t₃,t₄,t₅,t₆⟩ := seven_bits (dir G (v 0) (v 5)) (dir G (v 5) (v 6))
    (dir G (v 6) (v 7)) (dir G (v 7) (v 1)) (dir G (v 5) (p 3)) (dir G (v 6) (p 4)) (dir G (v 7) (p 5))
  obtain ⟨f,hf,a,fit⟩ := realize lib fiveRows sixRows h sTheorem tips girth theta copy chart s t
  obtain ⟨A,B,C,D,E,F,H⟩ := fit.left
  obtain ⟨P,Q,R,S,T,U,W⟩ := fit.right
  simp only [s₀,s₁,s₂,s₃,s₄,s₅,s₆,Function.comp_apply] at A B C D E F H
  simp only [t₀,t₁,t₂,t₃,t₄,t₅,t₆,Function.comp_apply] at P Q R S T U W
  apply chart.patch.maps_dir h.graph.oriented hf Finset.Subset.rfl a
  · intro e he
    change e ∈ [(0,1),(0,2),(2,3),(3,4),(4,1),(0,5),(5,6),(6,7),(7,1)] at he
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simpa only [dir,decide_eq_true forward] using (incident_true.2 fit.center)
    all_goals assumption
  · intro e he
    obtain ⟨j,_,rfl⟩ := List.mem_map.1 he
    fin_cases j <;> assumption

theorem separated_of_rows {G n} (h : CoreFailure n G) (sTheorem : Stmt.ObstructionTheorem)
    (tips : ObstructionTipSquare) (girth : Girth5 G) (theta : NoTheta G) : NoSharedPentagon G := by
  intro x y a b c d e f xy left right
  rcases shared girth theta xy left right with same | ⟨v,copy⟩
  · exact same
  · exact (h.bad (maps lib fiveRows sixRows h sTheorem tips girth theta copy)).elim

end Seven.PentagonUnion
