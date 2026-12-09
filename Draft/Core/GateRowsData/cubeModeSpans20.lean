module

public import Draft.Core.GateModeSpanRecord
public import Draft.Core.GateRowsData.cubeBook32
public import Draft.Core.GateRowsData.cubeBook33
public import Draft.Core.GateRowsData.cubeBook34

@[expose] public section

/-! # Complete prefix spans for the unrestricted physical gates -/

namespace Seven.GateBits.cubeModeSpans20

open GateSheet

def rows : List ModeRow := [
  cubeModes.m138028,
  cubeModes.m243004,
  cubeModes.m81166,
  cubeModes.m186142,
  cubeModes.m68044,
  cubeModes.m28678,
  cubeModes.m15556,
  cubeModes.m119074,
  cubeModes.m66586,
  cubeModes.m66100,
  cubeModes.m413428,
  cubeModes.m374062,
  cubeModes.m255964,
  cubeModes.m360940,
  cubeModes.m356566,
  cubeModes.m238468,
  cubeModes.m199102,
  cubeModes.m81004,
  cubeModes.m41638,
  cubeModes.m185980,
  cubeModes.m28516,
  cubeModes.m24142,
  cubeModes.m355108,
  cubeModes.m237010,
  cubeModes.m118912,
  cubeModes.m197644,
  cubeModes.m79546,
  cubeModes.m184522,
  cubeModes.m66424,
  cubeModes.m180148,
  cubeModes.m62050,
  cubeModes.m22684,
  cubeModes.m9562,
  cubeModes.m60592,
  cubeModes.m354622,
  cubeModes.m236524,
  cubeModes.m197158,
  cubeModes.m79060,
  cubeModes.m184036,
  cubeModes.m22198,
  cubeModes.m60106,
  cubeModes.m354460,
  cubeModes.m196996,
  cubeModes.m178042,
  cubeModes.m255910,
  cubeModes.m360886,
  cubeModes.m199048,
  cubeModes.m80950]

def codes := rows.map ModeRow.code

set_option maxRecDepth 10000 in
theorem allMatch : rows.all (spanMatches models[7]!) = true := by decide +kernel

theorem spans : SpanList models[7]! rows :=
  ⟨cubeBook32.complete138028,
   cubeBook32.complete243004,
   cubeBook32.complete81166,
   cubeBook33.complete186142,
   cubeBook33.complete68044,
   cubeBook33.complete28678,
   cubeBook33.complete15556,
   cubeBook33.complete119074,
   cubeBook33.complete66586,
   cubeBook33.complete66100,
   cubeBook33.complete413428,
   cubeBook33.complete374062,
   cubeBook33.complete255964,
   cubeBook33.complete360940,
   cubeBook33.complete356566,
   cubeBook33.complete238468,
   cubeBook33.complete199102,
   cubeBook33.complete81004,
   cubeBook33.complete41638,
   cubeBook33.complete185980,
   cubeBook33.complete28516,
   cubeBook33.complete24142,
   cubeBook33.complete355108,
   cubeBook33.complete237010,
   cubeBook33.complete118912,
   cubeBook33.complete197644,
   cubeBook33.complete79546,
   cubeBook33.complete184522,
   cubeBook33.complete66424,
   cubeBook33.complete180148,
   cubeBook33.complete62050,
   cubeBook33.complete22684,
   cubeBook34.complete9562,
   cubeBook34.complete60592,
   cubeBook34.complete354622,
   cubeBook34.complete236524,
   cubeBook34.complete197158,
   cubeBook34.complete79060,
   cubeBook34.complete184036,
   cubeBook34.complete22198,
   cubeBook34.complete60106,
   cubeBook34.complete354460,
   cubeBook34.complete196996,
   cubeBook34.complete178042,
   cubeBook34.complete255910,
   cubeBook34.complete360886,
   cubeBook34.complete199048,
   cubeBook34.complete80950,
   trivial⟩

theorem complete : ∀ w ∈ codes, Unrestricted models[7]! w :=
  fun _ mem => unrestricted_of_spans allMatch spans mem

end Seven.GateBits.cubeModeSpans20
