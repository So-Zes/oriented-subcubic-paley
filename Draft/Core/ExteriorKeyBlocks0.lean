module

public import Draft.Core.ExteriorKeys
public import Draft.Core.ExteriorRows0
public import Draft.Core.ExteriorRows1
public import Draft.Core.ExteriorRows2
public import Draft.Core.ExteriorRows3
public import Draft.Core.ExteriorRows4
public import Draft.Core.ExteriorRows5
public import Draft.Core.ExteriorRows6
public import Draft.Core.ExteriorRows7

@[expose] public section

/-! Index agreement for the certified exterior drawings. -/

namespace Seven.Bounded

set_option maxRecDepth 9000
set_option maxHeartbeats 0

theorem block0_keyAt : ∀ q : Fin 96,
    (block0[q.val]?).map Entry.mask = keyAt (96*0+q.val) := by decide +kernel

theorem block1_keyAt : ∀ q : Fin 96,
    (block1[q.val]?).map Entry.mask = keyAt (96*1+q.val) := by decide +kernel

theorem block2_keyAt : ∀ q : Fin 96,
    (block2[q.val]?).map Entry.mask = keyAt (96*2+q.val) := by decide +kernel

theorem block3_keyAt : ∀ q : Fin 96,
    (block3[q.val]?).map Entry.mask = keyAt (96*3+q.val) := by decide +kernel

theorem block4_keyAt : ∀ q : Fin 96,
    (block4[q.val]?).map Entry.mask = keyAt (96*4+q.val) := by decide +kernel

theorem block5_keyAt : ∀ q : Fin 96,
    (block5[q.val]?).map Entry.mask = keyAt (96*5+q.val) := by decide +kernel

theorem block6_keyAt : ∀ q : Fin 96,
    (block6[q.val]?).map Entry.mask = keyAt (96*6+q.val) := by decide +kernel

theorem block7_keyAt : ∀ q : Fin 96,
    (block7[q.val]?).map Entry.mask = keyAt (96*7+q.val) := by decide +kernel

end Seven.Bounded
