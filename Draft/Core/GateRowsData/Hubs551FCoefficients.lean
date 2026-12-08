import Draft.Core.GateRowsData.Hubs551F
import Draft.Core.GateRowsData.P1FW1
import Draft.Core.GateRowsData.P5FW14
import Draft.Core.GateRowsData.P5FW686

/-! # The three coefficient arrays of a signed star -/

namespace Seven.GateStar.Hubs551F

def projected : Projection := ⟨P5FW686.weights,P5FW14.weights,P1FW1.weights⟩
theorem fits : projected.Matches ⟨5,5,1⟩ false :=
  ⟨P5FW686.correct,P5FW14.correct,P1FW1.correct⟩

end Seven.GateStar.Hubs551F
