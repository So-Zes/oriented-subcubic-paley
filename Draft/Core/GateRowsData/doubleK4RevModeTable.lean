module

public import Draft.Core.GateRowsData.doubleK4RevModeSpans0
public import Draft.Core.GateRowsData.doubleK4RevModeSpans1
public import Draft.Core.GateRowsData.doubleK4RevModeSpans2
public import Draft.Core.GateRowsData.doubleK4RevModeSpans3

@[expose] public section

/-! # All unrestricted numerical charts of one elementary obstruction -/

namespace Seven.GateBits.doubleK4RevModeTable

open GateSheet

def codes := ((doubleK4RevModeSpans0.codes ++ doubleK4RevModeSpans1.codes) ++ (doubleK4RevModeSpans2.codes ++ doubleK4RevModeSpans3.codes))

theorem complete : ∀ w ∈ codes, Unrestricted models[12]! w := by
  simp only [codes, List.forall_mem_append]
  exact ⟨⟨doubleK4RevModeSpans0.complete, doubleK4RevModeSpans1.complete⟩, ⟨doubleK4RevModeSpans2.complete, doubleK4RevModeSpans3.complete⟩⟩

end Seven.GateBits.doubleK4RevModeTable
