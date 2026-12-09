module

public import Draft.Core.GateModeSpanRecord
public import Draft.Core.GateRowsData.cubeBook23
public import Draft.Core.GateRowsData.cubeBook24

@[expose] public section

/-! # Complete prefix spans for the unrestricted physical gates -/

namespace Seven.GateBits.cubeModeSpans14

open GateSheet

def rows : List ModeRow := [
  cubeModes.m28675,
  cubeModes.m205822,
  cubeModes.m87724,
  cubeModes.m48358,
  cubeModes.m35236,
  cubeModes.m43984,
  cubeModes.m30862,
  cubeModes.m138754,
  cubeModes.m66583,
  cubeModes.m243730,
  cubeModes.m125632,
  cubeModes.m86266,
  cubeModes.m73144,
  cubeModes.m81892,
  cubeModes.m186868,
  cubeModes.m68770,
  cubeModes.m29404,
  cubeModes.m16282,
  cubeModes.m119800,
  cubeModes.m67312,
  cubeModes.m85780,
  cubeModes.m28918,
  cubeModes.m66826,
  cubeModes.m218782,
  cubeModes.m43822,
  cubeModes.m256690,
  cubeModes.m22681,
  cubeModes.m199828,
  cubeModes.m81730,
  cubeModes.m42364,
  cubeModes.m29242,
  cubeModes.m24868,
  cubeModes.m237736,
  cubeModes.m119638,
  cubeModes.m80272,
  cubeModes.m67150,
  cubeModes.m180874,
  cubeModes.m62776,
  cubeModes.m23410,
  cubeModes.m10288,
  cubeModes.m197155,
  cubeModes.m374302,
  cubeModes.m256204,
  cubeModes.m216838,
  cubeModes.m98740,
  cubeModes.m203716,
  cubeModes.m199342,
  cubeModes.m81244]

def codes := rows.map ModeRow.code

set_option maxRecDepth 10000 in
theorem allMatch : rows.all (spanMatches models[7]!) = true := by decide +kernel

theorem spans : SpanList models[7]! rows :=
  ⟨cubeBook23.complete28675,
   cubeBook23.complete205822,
   cubeBook23.complete87724,
   cubeBook23.complete48358,
   cubeBook23.complete35236,
   cubeBook23.complete43984,
   cubeBook23.complete30862,
   cubeBook23.complete138754,
   cubeBook23.complete66583,
   cubeBook23.complete243730,
   cubeBook23.complete125632,
   cubeBook23.complete86266,
   cubeBook23.complete73144,
   cubeBook23.complete81892,
   cubeBook23.complete186868,
   cubeBook23.complete68770,
   cubeBook23.complete29404,
   cubeBook23.complete16282,
   cubeBook23.complete119800,
   cubeBook23.complete67312,
   cubeBook23.complete85780,
   cubeBook23.complete28918,
   cubeBook23.complete66826,
   cubeBook23.complete218782,
   cubeBook23.complete43822,
   cubeBook23.complete256690,
   cubeBook24.complete22681,
   cubeBook24.complete199828,
   cubeBook24.complete81730,
   cubeBook24.complete42364,
   cubeBook24.complete29242,
   cubeBook24.complete24868,
   cubeBook24.complete237736,
   cubeBook24.complete119638,
   cubeBook24.complete80272,
   cubeBook24.complete67150,
   cubeBook24.complete180874,
   cubeBook24.complete62776,
   cubeBook24.complete23410,
   cubeBook24.complete10288,
   cubeBook24.complete197155,
   cubeBook24.complete374302,
   cubeBook24.complete256204,
   cubeBook24.complete216838,
   cubeBook24.complete98740,
   cubeBook24.complete203716,
   cubeBook24.complete199342,
   cubeBook24.complete81244,
   trivial⟩

theorem complete : ∀ w ∈ codes, Unrestricted models[7]! w :=
  fun _ mem => unrestricted_of_spans allMatch spans mem

end Seven.GateBits.cubeModeSpans14
