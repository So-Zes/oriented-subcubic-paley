import Draft.Core.ExteriorKeys
import Draft.Core.ExteriorRows8
import Draft.Core.ExteriorRows9
import Draft.Core.ExteriorRows10
import Draft.Core.ExteriorRows11
import Draft.Core.ExteriorRows12
import Draft.Core.ExteriorRows13
import Draft.Core.ExteriorRows14
import Draft.Core.ExteriorRows15

/-! Index agreement for the certified exterior drawings. -/

namespace Seven.Bounded

set_option maxRecDepth 9000
set_option maxHeartbeats 0

theorem block8_keyAt : ∀ q : Fin 96,
    (block8[q.val]?).map Entry.mask = keyAt (96*8+q.val) := by decide +kernel

theorem block9_keyAt : ∀ q : Fin 96,
    (block9[q.val]?).map Entry.mask = keyAt (96*9+q.val) := by decide +kernel

theorem block10_keyAt : ∀ q : Fin 96,
    (block10[q.val]?).map Entry.mask = keyAt (96*10+q.val) := by decide +kernel

theorem block11_keyAt : ∀ q : Fin 96,
    (block11[q.val]?).map Entry.mask = keyAt (96*11+q.val) := by decide +kernel

theorem block12_keyAt : ∀ q : Fin 96,
    (block12[q.val]?).map Entry.mask = keyAt (96*12+q.val) := by decide +kernel

theorem block13_keyAt : ∀ q : Fin 96,
    (block13[q.val]?).map Entry.mask = keyAt (96*13+q.val) := by decide +kernel

theorem block14_keyAt : ∀ q : Fin 96,
    (block14[q.val]?).map Entry.mask = keyAt (96*14+q.val) := by decide +kernel

theorem block15_keyAt : ∀ q : Fin 96,
    (block15[q.val]?).map Entry.mask = keyAt (96*15+q.val) := by decide +kernel

end Seven.Bounded
