import Draft.Core.OneOpenFamily
import Draft.Core.OneOpenForks
import Draft.Core.OpenRotation

/-! # The verified 791 representatives supply every one-arm word rule -/

namespace Seven.OneOpen

instance resolvedRows : Tables record where
  start t q := ⟨startIndex t q,starts t q⟩
  step := step_witness
  run_ends := run_ends
  shared_ends := shared_ends
  scale := Rotations.scale
  shared_fork := shared_fork
  run_fork := run_fork

end Seven.OneOpen
