module

public import Draft.Core.GateRowsData.prism1ModeSpans0
public import Draft.Core.GateRowsData.prism1ModeSpans1
public import Draft.Core.GateRowsData.prism1ModeSpans2
public import Draft.Core.GateRowsData.prism1ModeSpans3

@[expose] public section

/-! # All unrestricted numerical charts of one elementary obstruction -/

namespace Seven.GateBits.prism1ModeTable

open GateSheet

def codes := ((prism1ModeSpans0.codes ++ prism1ModeSpans1.codes) ++ (prism1ModeSpans2.codes ++ prism1ModeSpans3.codes))

theorem complete : ∀ w ∈ codes, Unrestricted models[5]! w := by
  simp only [codes, List.forall_mem_append]
  exact ⟨⟨prism1ModeSpans0.complete, prism1ModeSpans1.complete⟩, ⟨prism1ModeSpans2.complete, prism1ModeSpans3.complete⟩⟩

end Seven.GateBits.prism1ModeTable
