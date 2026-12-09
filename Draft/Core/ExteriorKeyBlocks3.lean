module

public import Draft.Core.ExteriorKeys
public import Draft.Core.ExteriorRows24
public import Draft.Core.ExteriorRows25
public import Draft.Core.ExteriorRows26
public import Draft.Core.ExteriorRows27
public import Draft.Core.ExteriorRows28
public import Draft.Core.ExteriorRows29
public import Draft.Core.ExteriorRows30

@[expose] public section

/-! Index agreement for the certified exterior drawings. -/

namespace Seven.Bounded

set_option maxRecDepth 9000
set_option maxHeartbeats 0

theorem block24_keyAt : ∀ q : Fin 96,
    (block24[q.val]?).map Entry.mask = keyAt (96*24+q.val) := by decide +kernel

theorem block25_keyAt : ∀ q : Fin 96,
    (block25[q.val]?).map Entry.mask = keyAt (96*25+q.val) := by decide +kernel

theorem block26_keyAt : ∀ q : Fin 96,
    (block26[q.val]?).map Entry.mask = keyAt (96*26+q.val) := by decide +kernel

theorem block27_keyAt : ∀ q : Fin 96,
    (block27[q.val]?).map Entry.mask = keyAt (96*27+q.val) := by decide +kernel

theorem block28_keyAt : ∀ q : Fin 96,
    (block28[q.val]?).map Entry.mask = keyAt (96*28+q.val) := by decide +kernel

theorem block29_keyAt : ∀ q : Fin 96,
    (block29[q.val]?).map Entry.mask = keyAt (96*29+q.val) := by decide +kernel

theorem block30_keyAt : ∀ q : Fin 96,
    (block30[q.val]?).map Entry.mask = keyAt (96*30+q.val) := by decide +kernel

end Seven.Bounded
