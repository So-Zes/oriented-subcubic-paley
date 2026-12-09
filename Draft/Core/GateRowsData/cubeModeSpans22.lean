module

public import Draft.Core.GateModeSpanRecord
public import Draft.Core.GateRowsData.cubeBook36
public import Draft.Core.GateRowsData.cubeBook37

@[expose] public section

/-! # Complete prefix spans for the unrestricted physical gates -/

namespace Seven.GateBits.cubeModeSpans22

open GateSheet

def rows : List ModeRow := [
  cubeModes.m118348,
  cubeModes.m354382,
  cubeModes.m236284,
  cubeModes.m179422,
  cubeModes.m236230,
  cubeModes.m433028,
  cubeModes.m376166,
  cubeModes.m258068,
  cubeModes.m218702,
  cubeModes.m100604,
  cubeModes.m205580,
  cubeModes.m201206,
  cubeModes.m83108,
  cubeModes.m30620,
  cubeModes.m414074,
  cubeModes.m295976,
  cubeModes.m256610,
  cubeModes.m138512,
  cubeModes.m243488,
  cubeModes.m357212,
  cubeModes.m239114,
  cubeModes.m121016,
  cubeModes.m199748,
  cubeModes.m81650,
  cubeModes.m42284,
  cubeModes.m186626,
  cubeModes.m68528,
  cubeModes.m29162,
  cubeModes.m16040,
  cubeModes.m24788,
  cubeModes.m237656,
  cubeModes.m80192,
  cubeModes.m67070,
  cubeModes.m62696,
  cubeModes.m256124,
  cubeModes.m199262,
  cubeModes.m81164,
  cubeModes.m41798,
  cubeModes.m28676,
  cubeModes.m237170,
  cubeModes.m119072,
  cubeModes.m79706,
  cubeModes.m66584,
  cubeModes.m79220,
  cubeModes.m374060,
  cubeModes.m199100,
  cubeModes.m41636,
  cubeModes.m355106]

def codes := rows.map ModeRow.code

set_option maxRecDepth 10000 in
theorem allMatch : rows.all (spanMatches models[7]!) = true := by decide +kernel

theorem spans : SpanList models[7]! rows :=
  ⟨cubeBook36.complete118348,
   cubeBook36.complete354382,
   cubeBook36.complete236284,
   cubeBook36.complete179422,
   cubeBook36.complete236230,
   cubeBook36.complete433028,
   cubeBook36.complete376166,
   cubeBook36.complete258068,
   cubeBook36.complete218702,
   cubeBook36.complete100604,
   cubeBook36.complete205580,
   cubeBook36.complete201206,
   cubeBook36.complete83108,
   cubeBook36.complete30620,
   cubeBook36.complete414074,
   cubeBook36.complete295976,
   cubeBook36.complete256610,
   cubeBook36.complete138512,
   cubeBook36.complete243488,
   cubeBook36.complete357212,
   cubeBook36.complete239114,
   cubeBook36.complete121016,
   cubeBook36.complete199748,
   cubeBook37.complete81650,
   cubeBook37.complete42284,
   cubeBook37.complete186626,
   cubeBook37.complete68528,
   cubeBook37.complete29162,
   cubeBook37.complete16040,
   cubeBook37.complete24788,
   cubeBook37.complete237656,
   cubeBook37.complete80192,
   cubeBook37.complete67070,
   cubeBook37.complete62696,
   cubeBook37.complete256124,
   cubeBook37.complete199262,
   cubeBook37.complete81164,
   cubeBook37.complete41798,
   cubeBook37.complete28676,
   cubeBook37.complete237170,
   cubeBook37.complete119072,
   cubeBook37.complete79706,
   cubeBook37.complete66584,
   cubeBook37.complete79220,
   cubeBook37.complete374060,
   cubeBook37.complete199100,
   cubeBook37.complete41636,
   cubeBook37.complete355106,
   trivial⟩

theorem complete : ∀ w ∈ codes, Unrestricted models[7]! w :=
  fun _ mem => unrestricted_of_spans allMatch spans mem

end Seven.GateBits.cubeModeSpans22
