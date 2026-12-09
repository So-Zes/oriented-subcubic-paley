module

public import Draft.Core.GateRowsData.prism1RevModeSpans0
public import Draft.Core.GateRowsData.prism1RevModeSpans1
public import Draft.Core.GateRowsData.prism1RevModeSpans2
public import Draft.Core.GateRowsData.prism1RevModeSpans3

@[expose] public section

/-! # All unrestricted numerical charts of one elementary obstruction -/

namespace Seven.GateBits.prism1RevModeTable

open GateSheet

def codes := ((prism1RevModeSpans0.codes ++ prism1RevModeSpans1.codes) ++ (prism1RevModeSpans2.codes ++ prism1RevModeSpans3.codes))

theorem complete : ∀ w ∈ codes, Unrestricted models[11]! w := by
  simp only [codes, List.forall_mem_append]
  exact ⟨⟨prism1RevModeSpans0.complete, prism1RevModeSpans1.complete⟩, ⟨prism1RevModeSpans2.complete, prism1RevModeSpans3.complete⟩⟩

end Seven.GateBits.prism1RevModeTable
