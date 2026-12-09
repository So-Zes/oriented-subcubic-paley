module

public import Draft.Core.GateRowsData.Hubs352F
public import Draft.Core.GateRowsData.P2FW1
public import Draft.Core.GateRowsData.P3FW2401
public import Draft.Core.GateRowsData.P5FW49

@[expose] public section

/-! # The three coefficient arrays of a signed star -/

namespace Seven.GateStar.Hubs352F

def projected : Projection := ⟨P3FW2401.weights,P5FW49.weights,P2FW1.weights⟩
theorem fits : projected.Matches ⟨3,5,2⟩ false :=
  ⟨P3FW2401.correct,P5FW49.correct,P2FW1.correct⟩

set_option maxRecDepth 30000
set_option maxHeartbeats 0

private theorem page0_sound : chart.Span projected 0 49 :=
  HubTable.verified (lo := 0) (count := 49) (by decide +kernel)

private theorem page1_sound : chart.Span projected 49 98 :=
  HubTable.verified (lo := 49) (count := 49) (by decide +kernel)

private theorem page2_sound : chart.Span projected 98 147 :=
  HubTable.verified (lo := 98) (count := 49) (by decide +kernel)

private theorem page3_sound : chart.Span projected 147 196 :=
  HubTable.verified (lo := 147) (count := 49) (by decide +kernel)

private theorem page4_sound : chart.Span projected 196 245 :=
  HubTable.verified (lo := 196) (count := 49) (by decide +kernel)

private theorem page5_sound : chart.Span projected 245 294 :=
  HubTable.verified (lo := 245) (count := 49) (by decide +kernel)

private theorem page6_sound : chart.Span projected 294 343 :=
  HubTable.verified (lo := 294) (count := 49) (by decide +kernel)

theorem sound : chart.Span projected 0 343 :=
  page0_sound.append (page1_sound.append (page2_sound.append (page3_sound.append
    (page4_sound.append (page5_sound.append page6_sound)))))

end Seven.GateStar.Hubs352F
