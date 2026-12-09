module

public import Draft.Core.GateRowsData.Hubs001NCheck0
public import Draft.Core.GateRowsData.Hubs001NCheck1
public import Draft.Core.GateRowsData.Hubs001NCheck2
public import Draft.Core.GateRowsData.Hubs001NCheck3
public import Draft.Core.GateRowsData.Hubs001NCheck4
public import Draft.Core.GateRowsData.Hubs001NCheck5
public import Draft.Core.GateRowsData.Hubs001NCheck6

@[expose] public section

/-! # Agreement at every triple of shared colours -/

namespace Seven.GateStar.Hubs001N

theorem sound : chart.Span projected 0 343 :=
  span0.append (span1.append (span2.append (span3.append (span4.append (span5.append span6)))))

end Seven.GateStar.Hubs001N
