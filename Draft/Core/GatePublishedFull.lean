module

public import Draft.Core.GateFrameRecord

@[expose] public section

/-! # Unrestricted coverage on a printed gate with its numbered boundary slots -/

namespace Seven.GateSheet

def PublishedFull (P : GateMirror.Stencil) : Prop :=
  ∃ words : List Nat, GateMirror.coverage (GateMirror.radices P.kinds) P.rules words |||
    GateMirror.exceptions [] = Slice.ones (GateMirror.radices P.kinds)

/-- Two printed stencils with the same ordered slots and directed rules
use the same witnesses for every normalized exterior assignment. -/
theorem PublishedFull.of_table (P M : GateMirror.Stencil) (words bad : List Nat)
    (slots : P.kinds = M.kinds) (edges : P.rules = M.rules) (empty : bad = [])
    (checked : GateMirror.coverage (GateMirror.radices M.kinds) M.rules words |||
      GateMirror.exceptions bad = Slice.ones (GateMirror.radices M.kinds)) : PublishedFull P := by
  subst bad
  exact ⟨words, by simpa only [slots, edges] using checked⟩

end Seven.GateSheet
