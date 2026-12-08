import Draft.Core.GateRowsData.Hubs512FCheck0
import Draft.Core.GateRowsData.Hubs512FCheck1
import Draft.Core.GateRowsData.Hubs512FCheck2
import Draft.Core.GateRowsData.Hubs512FCheck3
import Draft.Core.GateRowsData.Hubs512FCheck4
import Draft.Core.GateRowsData.Hubs512FCheck5
import Draft.Core.GateRowsData.Hubs512FCheck6

/-! # Agreement at every triple of shared colours -/

namespace Seven.GateStar.Hubs512F

theorem sound : chart.Span projected 0 343 :=
  span0.append (span1.append (span2.append (span3.append (span4.append (span5.append span6)))))

end Seven.GateStar.Hubs512F
