module

public import Draft.Core.GateRowsData.Hubs422FCheck0
public import Draft.Core.GateRowsData.Hubs422FCheck1
public import Draft.Core.GateRowsData.Hubs422FCheck2
public import Draft.Core.GateRowsData.Hubs422FCheck3
public import Draft.Core.GateRowsData.Hubs422FCheck4
public import Draft.Core.GateRowsData.Hubs422FCheck5
public import Draft.Core.GateRowsData.Hubs422FCheck6

@[expose] public section

/-! # Agreement at every triple of shared colours -/

namespace Seven.GateStar.Hubs422F

theorem sound : chart.Span projected 0 343 :=
  span0.append (span1.append (span2.append (span3.append (span4.append (span5.append span6)))))

end Seven.GateStar.Hubs422F
