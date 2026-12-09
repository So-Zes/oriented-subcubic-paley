module

public import Draft.Core.GateG1Rows
public import Draft.Core.GateBucketRead

@[expose] public section

/-! # Separating the referee's numbered G1 rows from the remaining elementary gates -/

namespace Seven.GateCore

open GateTable GateModeBits

theorem G1Rows.read {j : Tag} {localCodes screened : List ℕ} (provided : G1Rows)
    (listed : records (GateG1.codes j ++ localCodes)=records screened)
    (localRows : ∀ w ∈ localCodes, (packedStencil j w).NamedBank) :
    ∀ w ∈ screened, (packedStencil j w).NamedBank := by
  intro w member
  have bit := (record_bit screened w).2 member
  rw [←listed] at bit
  rcases List.mem_append.1 ((record_bit _ w).1 bit) with known | localRow
  · exact Stencil.NamedBank.of_short (provided j w known)
  · exact localRows w localRow

end Seven.GateCore
