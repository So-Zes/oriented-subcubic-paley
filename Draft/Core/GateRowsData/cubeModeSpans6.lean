module

public import Draft.Core.GateModeSpanRecord
public import Draft.Core.GateRowsData.cubeBook10
public import Draft.Core.GateRowsData.cubeBook11

@[expose] public section

/-! # Complete prefix spans for the unrestricted physical gates -/

namespace Seven.GateBits.cubeModeSpans6

open GateSheet

def rows : List ModeRow := [
  cubeModes.m356526,
  cubeModes.m238428,
  cubeModes.m199062,
  cubeModes.m185940,
  cubeModes.m181566,
  cubeModes.m63468,
  cubeModes.m24102,
  cubeModes.m10980,
  cubeModes.m236970,
  cubeModes.m180108,
  cubeModes.m62010,
  cubeModes.m22644,
  cubeModes.m9522,
  cubeModes.m60552,
  cubeModes.m354582,
  cubeModes.m236484,
  cubeModes.m118386,
  cubeModes.m197118,
  cubeModes.m79020,
  cubeModes.m183996,
  cubeModes.m65898,
  cubeModes.m179622,
  cubeModes.m61524,
  cubeModes.m22158,
  cubeModes.m9036,
  cubeModes.m60066,
  cubeModes.m59580,
  cubeModes.m354420,
  cubeModes.m179460,
  cubeModes.m178002,
  cubeModes.m177516,
  cubeModes.m236268,
  cubeModes.m196902,
  cubeModes.m183780,
  cubeModes.m179406,
  cubeModes.m177948,
  cubeModes.m177462,
  cubeModes.m37182,
  cubeModes.m75090,
  cubeModes.m18228,
  cubeModes.m144588,
  cubeModes.m249564,
  cubeModes.m87726,
  cubeModes.m192702,
  cubeModes.m74604,
  cubeModes.m35238,
  cubeModes.m30864,
  cubeModes.m17742]

def codes := rows.map ModeRow.code

set_option maxRecDepth 10000 in
theorem allMatch : rows.all (spanMatches models[7]!) = true := by decide +kernel

theorem spans : SpanList models[7]! rows :=
  ⟨cubeBook10.complete356526,
   cubeBook10.complete238428,
   cubeBook10.complete199062,
   cubeBook10.complete185940,
   cubeBook10.complete181566,
   cubeBook10.complete63468,
   cubeBook10.complete24102,
   cubeBook10.complete10980,
   cubeBook10.complete236970,
   cubeBook10.complete180108,
   cubeBook10.complete62010,
   cubeBook10.complete22644,
   cubeBook10.complete9522,
   cubeBook10.complete60552,
   cubeBook10.complete354582,
   cubeBook10.complete236484,
   cubeBook10.complete118386,
   cubeBook10.complete197118,
   cubeBook10.complete79020,
   cubeBook10.complete183996,
   cubeBook10.complete65898,
   cubeBook10.complete179622,
   cubeBook10.complete61524,
   cubeBook10.complete22158,
   cubeBook10.complete9036,
   cubeBook10.complete60066,
   cubeBook10.complete59580,
   cubeBook10.complete354420,
   cubeBook10.complete179460,
   cubeBook11.complete178002,
   cubeBook11.complete177516,
   cubeBook11.complete236268,
   cubeBook11.complete196902,
   cubeBook11.complete183780,
   cubeBook11.complete179406,
   cubeBook11.complete177948,
   cubeBook11.complete177462,
   cubeBook11.complete37182,
   cubeBook11.complete75090,
   cubeBook11.complete18228,
   cubeBook11.complete144588,
   cubeBook11.complete249564,
   cubeBook11.complete87726,
   cubeBook11.complete192702,
   cubeBook11.complete74604,
   cubeBook11.complete35238,
   cubeBook11.complete30864,
   cubeBook11.complete17742,
   trivial⟩

theorem complete : ∀ w ∈ codes, Unrestricted models[7]! w :=
  fun _ mem => unrestricted_of_spans allMatch spans mem

end Seven.GateBits.cubeModeSpans6
