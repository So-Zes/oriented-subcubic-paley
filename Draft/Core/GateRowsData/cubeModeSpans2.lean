module

public import Draft.Core.GateModeSpanRecord
public import Draft.Core.GateRowsData.cubeBook3
public import Draft.Core.GateRowsData.cubeBook4
public import Draft.Core.GateRowsData.cubeBook5

@[expose] public section

/-! # Complete prefix spans for the unrestricted physical gates -/

namespace Seven.GateBits.cubeModeSpans2

open GateSheet

def rows : List ModeRow := [
  cubeModes.m27756,
  cubeModes.m46224,
  cubeModes.m27270,
  cubeModes.m14148,
  cubeModes.m216648,
  cubeModes.m41688,
  cubeModes.m197694,
  cubeModes.m79596,
  cubeModes.m40230,
  cubeModes.m184572,
  cubeModes.m27108,
  cubeModes.m8154,
  cubeModes.m39744,
  cubeModes.m87732,
  cubeModes.m30870,
  cubeModes.m125640,
  cubeModes.m68778,
  cubeModes.m11916,
  cubeModes.m138276,
  cubeModes.m243252,
  cubeModes.m125154,
  cubeModes.m85788,
  cubeModes.m72666,
  cubeModes.m81414,
  cubeModes.m186390,
  cubeModes.m68292,
  cubeModes.m28926,
  cubeModes.m15804,
  cubeModes.m119322,
  cubeModes.m66834,
  cubeModes.m256212,
  cubeModes.m22203,
  cubeModes.m199350,
  cubeModes.m81252,
  cubeModes.m41886,
  cubeModes.m28764,
  cubeModes.m24390,
  cubeModes.m60111,
  cubeModes.m237258,
  cubeModes.m119160,
  cubeModes.m79794,
  cubeModes.m66672,
  cubeModes.m180396,
  cubeModes.m62298,
  cubeModes.m22932,
  cubeModes.m9810,
  cubeModes.m60840,
  cubeModes.m354870]

def codes := rows.map ModeRow.code

set_option maxRecDepth 10000 in
theorem allMatch : rows.all (spanMatches models[7]!) = true := by decide +kernel

theorem spans : SpanList models[7]! rows :=
  ⟨cubeBook3.complete27756,
   cubeBook3.complete46224,
   cubeBook3.complete27270,
   cubeBook3.complete14148,
   cubeBook3.complete216648,
   cubeBook3.complete41688,
   cubeBook3.complete197694,
   cubeBook3.complete79596,
   cubeBook3.complete40230,
   cubeBook3.complete184572,
   cubeBook3.complete27108,
   cubeBook3.complete8154,
   cubeBook3.complete39744,
   cubeBook3.complete87732,
   cubeBook3.complete30870,
   cubeBook3.complete125640,
   cubeBook4.complete68778,
   cubeBook4.complete11916,
   cubeBook4.complete138276,
   cubeBook4.complete243252,
   cubeBook4.complete125154,
   cubeBook4.complete85788,
   cubeBook4.complete72666,
   cubeBook4.complete81414,
   cubeBook4.complete186390,
   cubeBook4.complete68292,
   cubeBook4.complete28926,
   cubeBook4.complete15804,
   cubeBook4.complete119322,
   cubeBook4.complete66834,
   cubeBook4.complete256212,
   cubeBook4.complete22203,
   cubeBook4.complete199350,
   cubeBook4.complete81252,
   cubeBook4.complete41886,
   cubeBook4.complete28764,
   cubeBook4.complete24390,
   cubeBook4.complete60111,
   cubeBook4.complete237258,
   cubeBook4.complete119160,
   cubeBook4.complete79794,
   cubeBook4.complete66672,
   cubeBook4.complete180396,
   cubeBook4.complete62298,
   cubeBook4.complete22932,
   cubeBook5.complete9810,
   cubeBook5.complete60840,
   cubeBook5.complete354870,
   trivial⟩

theorem complete : ∀ w ∈ codes, Unrestricted models[7]! w :=
  fun _ mem => unrestricted_of_spans allMatch spans mem

end Seven.GateBits.cubeModeSpans2
