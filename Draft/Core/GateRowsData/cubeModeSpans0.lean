module

public import Draft.Core.GateModeSpanRecord
public import Draft.Core.GateRowsData.cubeBook0
public import Draft.Core.GateRowsData.cubeBook1

@[expose] public section

/-! # Complete prefix spans for the unrestricted physical gates -/

namespace Seven.GateBits.cubeModeSpans0

open GateSheet

def rows : List ModeRow := [
  cubeModes.m92340,
  cubeModes.m35478,
  cubeModes.m73386,
  cubeModes.m16524,
  cubeModes.m48438,
  cubeModes.m86346,
  cubeModes.m29484,
  cubeModes.m67392,
  cubeModes.m10530,
  cubeModes.m98982,
  cubeModes.m203958,
  cubeModes.m85860,
  cubeModes.m46494,
  cubeModes.m33372,
  cubeModes.m42120,
  cubeModes.m28998,
  cubeModes.m80028,
  cubeModes.m185004,
  cubeModes.m66906,
  cubeModes.m27540,
  cubeModes.m14418,
  cubeModes.m216918,
  cubeModes.m41958,
  cubeModes.m197964,
  cubeModes.m79866,
  cubeModes.m40500,
  cubeModes.m27378,
  cubeModes.m23004,
  cubeModes.m179010,
  cubeModes.m60912,
  cubeModes.m21546,
  cubeModes.m8424,
  cubeModes.m197478,
  cubeModes.m79380,
  cubeModes.m26892,
  cubeModes.m21060,
  cubeModes.m35748,
  cubeModes.m73656,
  cubeModes.m16794,
  cubeModes.m105246,
  cubeModes.m210222,
  cubeModes.m48384,
  cubeModes.m35262,
  cubeModes.m86292,
  cubeModes.m191268,
  cubeModes.m73170,
  cubeModes.m33804,
  cubeModes.m29430]

def codes := rows.map ModeRow.code

set_option maxRecDepth 10000 in
theorem allMatch : rows.all (spanMatches models[7]!) = true := by decide +kernel

theorem spans : SpanList models[7]! rows :=
  ⟨cubeBook0.complete92340,
   cubeBook0.complete35478,
   cubeBook0.complete73386,
   cubeBook0.complete16524,
   cubeBook0.complete48438,
   cubeBook0.complete86346,
   cubeBook0.complete29484,
   cubeBook0.complete67392,
   cubeBook0.complete10530,
   cubeBook0.complete98982,
   cubeBook0.complete203958,
   cubeBook0.complete85860,
   cubeBook0.complete46494,
   cubeBook0.complete33372,
   cubeBook0.complete42120,
   cubeBook0.complete28998,
   cubeBook0.complete80028,
   cubeBook0.complete185004,
   cubeBook0.complete66906,
   cubeBook0.complete27540,
   cubeBook0.complete14418,
   cubeBook0.complete216918,
   cubeBook0.complete41958,
   cubeBook0.complete197964,
   cubeBook0.complete79866,
   cubeBook0.complete40500,
   cubeBook0.complete27378,
   cubeBook0.complete23004,
   cubeBook1.complete179010,
   cubeBook1.complete60912,
   cubeBook1.complete21546,
   cubeBook1.complete8424,
   cubeBook1.complete197478,
   cubeBook1.complete79380,
   cubeBook1.complete26892,
   cubeBook1.complete21060,
   cubeBook1.complete35748,
   cubeBook1.complete73656,
   cubeBook1.complete16794,
   cubeBook1.complete105246,
   cubeBook1.complete210222,
   cubeBook1.complete48384,
   cubeBook1.complete35262,
   cubeBook1.complete86292,
   cubeBook1.complete191268,
   cubeBook1.complete73170,
   cubeBook1.complete33804,
   cubeBook1.complete29430,
   trivial⟩

theorem complete : ∀ w ∈ codes, Unrestricted models[7]! w :=
  fun _ mem => unrestricted_of_spans allMatch spans mem

end Seven.GateBits.cubeModeSpans0
