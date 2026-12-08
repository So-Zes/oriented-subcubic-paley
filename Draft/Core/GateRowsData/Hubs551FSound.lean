import Draft.Core.GateRowsData.Hubs551FCheck0
import Draft.Core.GateRowsData.Hubs551FCheck1
import Draft.Core.GateRowsData.Hubs551FCheck2
import Draft.Core.GateRowsData.Hubs551FCheck3
import Draft.Core.GateRowsData.Hubs551FCheck4
import Draft.Core.GateRowsData.Hubs551FCheck5
import Draft.Core.GateRowsData.Hubs551FCheck6

/-! # Agreement at every triple of shared colours -/

namespace Seven.GateStar.Hubs551F

theorem sound : chart.Span projected 0 343 :=
  span0.append (span1.append (span2.append (span3.append (span4.append (span5.append span6)))))

end Seven.GateStar.Hubs551F
