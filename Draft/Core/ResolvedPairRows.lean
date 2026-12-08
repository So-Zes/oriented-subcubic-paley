import Draft.Core.ResolvedOpenRows
import Draft.Core.TwoOpenTables
import Draft.Core.PairRowRules

/-! # The verified B and E rows realize the pair-front interface -/

namespace Seven.TwoOpen

instance resolvedRows : Tables OneOpen.record where
  code := code
  b_seed := b_seed
  e_seed := e_seed
  b_step := b_step
  e_step := e_step
  b_one := b_one
  b_both := b_both
  e_last := e_last

end Seven.TwoOpen
