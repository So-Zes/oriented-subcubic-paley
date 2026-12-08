import Draft.Core.GateRowsData.K33_0Symmetries0
import Draft.Core.GateRowsData.K33_0Symmetries1
import Draft.Core.GateRowsData.K33_0Symmetries2
import Draft.Core.GateRowsData.K33_0Symmetries3
import Draft.Core.GateRowsData.K33_0Symmetries4
import Draft.Core.GateRowsData.K33_0Symmetries5
import Draft.Core.GateRowsData.K33_0Symmetries6
import Draft.Core.GateRowsData.K33_0Symmetries7
import Draft.Core.GateRowsData.K33_0Symmetries8
import Draft.Core.GateRowsData.K33_0Symmetries9
import Draft.Core.GateRowsData.K33_0Symmetries10
import Draft.Core.GateRowsData.K33_0Symmetries11
import Draft.Core.GateRowsData.K33_0Symmetries12
import Draft.Core.GateRowsData.K33_0Symmetries13

/-! # Complete G1 rows in the other eligible printed order -/

namespace Seven.GateSheet.K33_0RenamedG1

open GateBits

def codes := K33_0Symmetries0.codes ++ K33_0Symmetries1.codes ++ K33_0Symmetries2.codes ++ K33_0Symmetries3.codes ++ K33_0Symmetries4.codes ++ K33_0Symmetries5.codes ++ K33_0Symmetries6.codes ++ K33_0Symmetries7.codes ++ K33_0Symmetries8.codes ++ K33_0Symmetries9.codes ++ K33_0Symmetries10.codes ++ K33_0Symmetries11.codes ++ K33_0Symmetries12.codes ++ K33_0Symmetries13.codes

theorem complete : ∀ w ∈ codes, Reordered models[8]! w := by
  simp only [codes,List.forall_mem_append]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨K33_0Symmetries0.complete,K33_0Symmetries1.complete⟩,K33_0Symmetries2.complete⟩,K33_0Symmetries3.complete⟩,K33_0Symmetries4.complete⟩,K33_0Symmetries5.complete⟩,K33_0Symmetries6.complete⟩,K33_0Symmetries7.complete⟩,K33_0Symmetries8.complete⟩,K33_0Symmetries9.complete⟩,K33_0Symmetries10.complete⟩,K33_0Symmetries11.complete⟩,K33_0Symmetries12.complete⟩,K33_0Symmetries13.complete⟩

end Seven.GateSheet.K33_0RenamedG1
