import Draft.Core.GateRowsData.Hubs221FCheck0
import Draft.Core.GateRowsData.Hubs221FCheck1
import Draft.Core.GateRowsData.Hubs221FCheck2
import Draft.Core.GateRowsData.Hubs221FCheck3
import Draft.Core.GateRowsData.Hubs221FCheck4
import Draft.Core.GateRowsData.Hubs221FCheck5
import Draft.Core.GateRowsData.Hubs221FCheck6

/-! # Agreement at every triple of shared colours -/

namespace Seven.GateStar.Hubs221F

theorem sound : chart.Span projected 0 343 :=
  span0.append (span1.append (span2.append (span3.append (span4.append (span5.append span6)))))

end Seven.GateStar.Hubs221F
