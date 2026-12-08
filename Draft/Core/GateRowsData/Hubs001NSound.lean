import Draft.Core.GateRowsData.Hubs001NCheck0
import Draft.Core.GateRowsData.Hubs001NCheck1
import Draft.Core.GateRowsData.Hubs001NCheck2
import Draft.Core.GateRowsData.Hubs001NCheck3
import Draft.Core.GateRowsData.Hubs001NCheck4
import Draft.Core.GateRowsData.Hubs001NCheck5
import Draft.Core.GateRowsData.Hubs001NCheck6

/-! # Agreement at every triple of shared colours -/

namespace Seven.GateStar.Hubs001N

theorem sound : chart.Span projected 0 343 :=
  span0.append (span1.append (span2.append (span3.append (span4.append (span5.append span6)))))

end Seven.GateStar.Hubs001N
