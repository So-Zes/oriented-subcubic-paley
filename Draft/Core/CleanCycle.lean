module

public import Draft.Core.WindowRestore
public import Draft.Core.SingletonTree

@[expose] public section

/-! The clean-cycle case of the blocking dichotomy, Proposition 9.2. -/

namespace Seven
open CleanWindow

private theorem no_forward_chart {n G K k} (h : CoreFailure n G) (s : Stmt.ObstructionTheorem)
    (girth : Girth5 G) (sep : NoSharedPentagon G) (p : CycleChart G K true k) : False := by
  obtain ⟨q,independent⟩ := p.choose_window girth sep
  obtain ⟨w⟩ := exists_arms q h.graph girth independent
  have ne : w.removed.Nonempty := ⟨_,Finset.mem_union_left _ (q.member 0)⟩
  have map := h.map_few_marks s girth sep w.family w.subset ne w.small
  obtain ⟨f,hf,zero⟩ := map.normalise₁ (q.o 4) 0
  obtain ⟨m⟩ := w.exists_menus hf
  obtain ⟨ch⟩ := w.exists_choice m girth zero
  exact h.bad (ch.restore h.graph.oriented hf)

theorem CoreFailure.no_clean_cycle {n G K s p l} (h : CoreFailure n G) (theoremS : Stmt.ObstructionTheorem)
    (girth : Girth5 G) (sep : NoSharedPentagon G) : ¬ CleanBlockingCycle G K s p l := by
  intro clean
  obtain ⟨k,⟨chart⟩⟩ := exists_chart h.graph clean
  cases s
  · have backwards : CoreFailure n (rev G) := ⟨h.ten,h.smaller,h.graph.rev,by simpa using h.order,
      fun map => h.bad (maps_rev.1 map)⟩
    have apart : NoSharedPentagon (rev G) := by simpa only [NoSharedPentagon,PentPath,nb_rev] using sep
    exact no_forward_chart backwards theoremS (girth5_rev.2 girth) apart chart.reverse
  · exact no_forward_chart h theoremS girth sep chart

end Seven
