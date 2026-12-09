module

public import Draft.Core.GateRowsData.doubleK4ModeSpans0
public import Draft.Core.GateRowsData.doubleK4ModeSpans1
public import Draft.Core.GateRowsData.doubleK4ModeSpans2
public import Draft.Core.GateRowsData.doubleK4ModeSpans3

@[expose] public section

/-! # All unrestricted numerical charts of one elementary obstruction -/

namespace Seven.GateBits.doubleK4ModeTable

open GateSheet

def codes := ((doubleK4ModeSpans0.codes ++ doubleK4ModeSpans1.codes) ++ (doubleK4ModeSpans2.codes ++ doubleK4ModeSpans3.codes))

theorem complete : ∀ w ∈ codes, Unrestricted models[6]! w := by
  simp only [codes, List.forall_mem_append]
  exact ⟨⟨doubleK4ModeSpans0.complete, doubleK4ModeSpans1.complete⟩, ⟨doubleK4ModeSpans2.complete, doubleK4ModeSpans3.complete⟩⟩

end Seven.GateBits.doubleK4ModeTable
