module

public import Draft.Core.GateModeSpanRecord
public import Draft.Core.GateRowsData.cubeBook19
public import Draft.Core.GateRowsData.cubeBook20
public import Draft.Core.GateRowsData.cubeBook21

@[expose] public section

/-! # Complete prefix spans for the unrestricted physical gates -/

namespace Seven.GateBits.cubeModeSpans12

open GateSheet

def rows : List ModeRow := [
  cubeModes.m238404,
  cubeModes.m181542,
  cubeModes.m63444,
  cubeModes.m24078,
  cubeModes.m10956,
  cubeModes.m61986,
  cubeModes.m236460,
  cubeModes.m118362,
  cubeModes.m61500,
  cubeModes.m179436,
  cubeModes.m354342,
  cubeModes.m236244,
  cubeModes.m179382,
  cubeModes.m301812,
  cubeModes.m244950,
  cubeModes.m126852,
  cubeModes.m87486,
  cubeModes.m192462,
  cubeModes.m74364,
  cubeModes.m188088,
  cubeModes.m69990,
  cubeModes.m30624,
  cubeModes.m125394,
  cubeModes.m68532,
  cubeModes.m16044,
  cubeModes.m124908,
  cubeModes.m68046,
  cubeModes.m15558,
  cubeModes.m413430,
  cubeModes.m295332,
  cubeModes.m255966,
  cubeModes.m360942,
  cubeModes.m242844,
  cubeModes.m356568,
  cubeModes.m238470,
  cubeModes.m120372,
  cubeModes.m199104,
  cubeModes.m81006,
  cubeModes.m41640,
  cubeModes.m185982,
  cubeModes.m67884,
  cubeModes.m28518,
  cubeModes.m15396,
  cubeModes.m11022,
  cubeModes.m237012,
  cubeModes.m118914,
  cubeModes.m79548,
  cubeModes.m184524]

def codes := rows.map ModeRow.code

set_option maxRecDepth 10000 in
theorem allMatch : rows.all (spanMatches models[7]!) = true := by decide +kernel

theorem spans : SpanList models[7]! rows :=
  ⟨cubeBook19.complete238404,
   cubeBook19.complete181542,
   cubeBook19.complete63444,
   cubeBook19.complete24078,
   cubeBook19.complete10956,
   cubeBook19.complete61986,
   cubeBook20.complete236460,
   cubeBook20.complete118362,
   cubeBook20.complete61500,
   cubeBook20.complete179436,
   cubeBook20.complete354342,
   cubeBook20.complete236244,
   cubeBook20.complete179382,
   cubeBook20.complete301812,
   cubeBook20.complete244950,
   cubeBook20.complete126852,
   cubeBook20.complete87486,
   cubeBook20.complete192462,
   cubeBook20.complete74364,
   cubeBook20.complete188088,
   cubeBook20.complete69990,
   cubeBook20.complete30624,
   cubeBook20.complete125394,
   cubeBook20.complete68532,
   cubeBook20.complete16044,
   cubeBook20.complete124908,
   cubeBook20.complete68046,
   cubeBook20.complete15558,
   cubeBook20.complete413430,
   cubeBook20.complete295332,
   cubeBook20.complete255966,
   cubeBook20.complete360942,
   cubeBook20.complete242844,
   cubeBook21.complete356568,
   cubeBook21.complete238470,
   cubeBook21.complete120372,
   cubeBook21.complete199104,
   cubeBook21.complete81006,
   cubeBook21.complete41640,
   cubeBook21.complete185982,
   cubeBook21.complete67884,
   cubeBook21.complete28518,
   cubeBook21.complete15396,
   cubeBook21.complete11022,
   cubeBook21.complete237012,
   cubeBook21.complete118914,
   cubeBook21.complete79548,
   cubeBook21.complete184524,
   trivial⟩

theorem complete : ∀ w ∈ codes, Unrestricted models[7]! w :=
  fun _ mem => unrestricted_of_spans allMatch spans mem

end Seven.GateBits.cubeModeSpans12
