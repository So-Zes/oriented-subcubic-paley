module

public import Draft.Core.GatePackedExceptions
public import Draft.Core.GateRowsData.alpha1betaModesPart1

@[expose] public section

/-! # The original signed boundary words at their published positions -/

namespace Seven.GateSheet.SignedMode1x879

open GateBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def values : ExceptionBlocks := ⟨24,#[0xae543fac6021aa5e85aa5e82a8514aa436dda01c6d9f93c09f92389f91ba9f81a99f81a69f801e9f69db9f607f9eab459eaaf19e0f359c689d9bac5398c96395cbd194a42d9165878fab0d8dade98ba0b689937e878646878641831e74831e6f8317378316738313b7830d97828f0e828a2f81aca681ac1a815e9e7f58237d4aeb7d4ae579307577234374ecdd74ecd774eb8774e87774e77b74e46b74a534749261731a917319e97308d3668597664fef660a2a],12,0xc70f26c5ec36c3b942c2672ebd81a2bc355abacd9eba92c5b6b189b33f89b0eccfaeda03⟩

theorem physical : values.words = alpha1betaModes.m879.bad := rfl

end Seven.GateSheet.SignedMode1x879
