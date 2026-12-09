module

public import Draft.Core.GateRowsData.prism0ModeSpans0
public import Draft.Core.GateRowsData.prism0ModeSpans1
public import Draft.Core.GateRowsData.prism0ModeSpans2
public import Draft.Core.GateRowsData.prism0ModeSpans3

@[expose] public section

/-! # All unrestricted numerical charts of one elementary obstruction -/

namespace Seven.GateBits.prism0ModeTable

open GateSheet

def codes := ((prism0ModeSpans0.codes ++ prism0ModeSpans1.codes) ++ (prism0ModeSpans2.codes ++ prism0ModeSpans3.codes))

theorem complete : ∀ w ∈ codes, Unrestricted models[4]! w := by
  simp only [codes, List.forall_mem_append]
  exact ⟨⟨prism0ModeSpans0.complete, prism0ModeSpans1.complete⟩, ⟨prism0ModeSpans2.complete, prism0ModeSpans3.complete⟩⟩

end Seven.GateBits.prism0ModeTable
