module

public import Draft.Core.ExteriorKeys
public import Draft.Core.ExteriorRows16
public import Draft.Core.ExteriorRows17
public import Draft.Core.ExteriorRows18
public import Draft.Core.ExteriorRows19
public import Draft.Core.ExteriorRows20
public import Draft.Core.ExteriorRows21
public import Draft.Core.ExteriorRows22
public import Draft.Core.ExteriorRows23

@[expose] public section

/-! Index agreement for the certified exterior drawings. -/

namespace Seven.Bounded

set_option maxRecDepth 9000
set_option maxHeartbeats 0

theorem block16_keyAt : ∀ q : Fin 96,
    (block16[q.val]?).map Entry.mask = keyAt (96*16+q.val) := by decide +kernel

theorem block17_keyAt : ∀ q : Fin 96,
    (block17[q.val]?).map Entry.mask = keyAt (96*17+q.val) := by decide +kernel

theorem block18_keyAt : ∀ q : Fin 96,
    (block18[q.val]?).map Entry.mask = keyAt (96*18+q.val) := by decide +kernel

theorem block19_keyAt : ∀ q : Fin 96,
    (block19[q.val]?).map Entry.mask = keyAt (96*19+q.val) := by decide +kernel

theorem block20_keyAt : ∀ q : Fin 96,
    (block20[q.val]?).map Entry.mask = keyAt (96*20+q.val) := by decide +kernel

theorem block21_keyAt : ∀ q : Fin 96,
    (block21[q.val]?).map Entry.mask = keyAt (96*21+q.val) := by decide +kernel

theorem block22_keyAt : ∀ q : Fin 96,
    (block22[q.val]?).map Entry.mask = keyAt (96*22+q.val) := by decide +kernel

theorem block23_keyAt : ∀ q : Fin 96,
    (block23[q.val]?).map Entry.mask = keyAt (96*23+q.val) := by decide +kernel

end Seven.Bounded
