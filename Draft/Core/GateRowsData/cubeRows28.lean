module

public import Draft.Core.GateRowsData.Suffix01212
public import Draft.Core.GateRowsData.Suffix021111
public import Draft.Core.GateRowsData.Suffix02112
public import Draft.Core.GateRowsData.Suffix02121
public import Draft.Core.GateRowsData.Suffix02211
public import Draft.Core.GateRowsData.Suffix111111
public import Draft.Core.GateRowsData.cubeModes
public import Draft.Core.GateBlockSpan

@[expose] public section

/-! # Checked boundary blocks for the cube elementary gate -/

namespace Seven.GateBits.cubeRows28

def input0 : Chunk := ⟨0,
      wordBlock 24 28 0x10e54a10e54d29eadc29eb1d3506963507964e0d254e0d655356735357b15998dc622b217291ae86bcae86bd6a988acba11c94ab40f3c5a15d29eb1c535671622a6174688286bcaaa11d14b83441c0c68acc5304⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified0 : cubeModes.m178044.check models[7]! input0 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix02211.fits (by decide +kernel)

def input1 : Chunk := ⟨0,
      wordBlock 24 27 0x558d40a33a610e44a2ec56a3506963507964e0d254e0d655357b15998dc622b217291ae86bd6a9723b1988a4b988acbab40f3c0c64bc5a15d29eb1c622a6174688286bcaaa11d14b83441c0c68acc5304⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified1 : cubeModes.m177558.check models[7]! input1 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix02211.fits (by decide +kernel)

def input2 : Chunk := ⟨0,
      wordBlock 24 38 0xba346ecd53332ab7962ab7b12d0b1d2ec54251ed6551ed6a5a0673629894705a4b706a4a7468947601ae7621b1875acb875adc948cae972381a3444aa83d21b900f3b910dcc1a321c1a325c43696c45694cc815dccc16a2d5b1c5a367162c882705a6194ecaaa32441a86d14c19304c4368a⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified2 : cubeModes.m242790.check models[7]! input2 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix021111.fits (by decide +kernel)

def input3 : Chunk := ⟨0,
      wordBlock 24 37 0x6254d08c8d31113a61153b129eb252ab7962ab7b12d0b2551ed6551ed6a53564b5998c4629894705a4b706a4a7601ae86bc96875adc948c96972381a3444aa83d21b900f3b910dcc0c653c1a321c45694cc815dccc16a2d5b1c5a367162c882705a6194ecaaa86d14c19304c4368a⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified3 : cubeModes.m185928.check models[7]! input3 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix021111.fits (by decide +kernel)

def input4 : Chunk := ⟨0,
      wordBlock 24 40 0x2d0b1d51ed6551ed6a53564b5a06735a364a622b0d629884629894629896706a4a7468947601ae7621b186bc96875acb875adc948c96948cae94ec94972381a34442a3444aa86d25b8344ab900f3b910dcc0c653c1a301c1a325c43696c45694cc5321cc815dccc16a2d5b1c5a367162c882705a61a86d14⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified4 : cubeModes.m67830.check models[7]! input4 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix021111.fits (by decide +kernel)

def input5 : Chunk := ⟨0,
      wordBlock 24 39 0xccc313cde3042d0b1d53564b5a064b629894629896705a4b706a4a7468947601ae7621b186bc96875acb948cae94ec94972381a11ca6a34442a3444aa3444ba83d21a86d25b8344ab900f3b910dcc0c653c1a301c1a321c45694cc815dccc16a2d5b1c5a367162c882705a6194ecaaa32441c4368a⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified5 : cubeModes.m28464.check models[7]! input5 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix021111.fits (by decide +kernel)

def input6 : Chunk := ⟨0,
      wordBlock 24 21 0x62c882a32441a86d14c1930429bb213526b04e4d6a53678a72d1b174089686dd54976382989adcc5b16acc032505289d0a433310946e624b0ba12ca5c09656⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified6 : cubeModes.m15342.check models[7]! input6 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix02112.fits (by decide +kernel)

def input7 : Chunk := ⟨0,
      wordBlock 24 38 0x875b1c988d13999a66c29304ce033306254d10e56a1113a629eb252ab7962ab7b12ec54251ed6551ed6a53564b5998c4622b0d629884629896746894875acb875adc972381a11ca6a34442a86d25b8344ab900f3c0c653c1a301c1a321cc53212d5b1c5a3671705a6194ecaaa86d14c4368a⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified7 : cubeModes.m66372.check models[7]! input7 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix021111.fits (by decide +kernel)

def input8 : Chunk := ⟨0,
      wordBlock 24 37 0x29eb252ab7962ab7b12d5b212ec54251ed6551ed6a53564b5998c45a364a622b0d6298846298967468947601ae86bc96875acb875adc948cae972381a34442a3444aa3444bb8344ab900f3c0c653c1a301c1a325cc5321cc815d2d5b1c5a3671705a6194ecaaa32441a86d14c4368a⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified8 : cubeModes.m65886.check models[7]! input8 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix021111.fits (by decide +kernel)

def input9 : Chunk := ⟨0,
      wordBlock 24 24 0xcc815d011330022468255adc255ae126b54226b69626b6b149e8c449ed2549ed2a4a378a4a37b16c5b2190ed5490ed6a935381935a4b935a5cb46c94d8364a6e0b0bb46ca5d83656⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified9 : cubeModes.m354408.check models[7]! input9 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix02112.fits (by decide +kernel)

def input10 : Chunk := ⟨0,
      wordBlock 24 37 0xba346ec5a68dcec33308e8d41153a11153b129eb252ab7962ab7b12ec54251ed6551ed6a5998c45a06735a364a6298967468947601ae86bc96875acb875adc972381a3444bb8344ab900f3c1a301c1a325cc5321cc815dccc16a2d5b1c62c882705a6194ecaaa32441a86d14c4368a⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified10 : cubeModes.m236310.check models[7]! input10 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix021111.fits (by decide +kernel)

def input11 : Chunk := ⟨0,
      wordBlock 24 38 0x8c8d31113a61153a11153b129eb252ab7962ab7b12d5b212ec54251ed6551ed6a53564b5998c45a364a629884629894629896705a4b706a4a7621b186bc96875acb875adc948cae94ec94972381a34442a83d21b8344ab900f3b910dcc1a301c1a325c43696cc815dccc16a705a61a32441⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified11 : cubeModes.m196944.check models[7]! input11 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix021111.fits (by decide +kernel)

def input12 : Chunk := ⟨0,
      wordBlock 24 37 0x6356a08e8d408e8dc1153a11153b12ab7962d0b2551ed6551ed6a53564b5a064b5a364a629894706a4a7601ae875acb875adc948c9694ec94a3444aa86d25b8344ab900f3c0c653c1a321c43696cc5321cc815d2d5b1c5a367162c882705a6194ecaaa32441a86d14c19304c4368a⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified12 : cubeModes.m183822.check models[7]! input12 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix021111.fits (by decide +kernel)

def input13 : Chunk := ⟨0,
      wordBlock 24 23 0x62c882705a61a32441a86d14c19304c4368a0558a10a330a10e45429eb2a53565c622b2872914486bcb1a11cb0ab4182c0c65835069d4e0d337468a5988a6eb83456cc530b⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified13 : cubeModes.m183768.check models[7]! input13 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix02211.fits (by decide +kernel)

def input14 : Chunk := ⟨0,
      wordBlock 24 25 0x3487965156735916705918dc61ab2575a8819623b19a0acb9a3a4aa2c442ba9444c3464bcf530128eb1c515671619a6661aa61719a6675e882863caaa2cd13aacd13bab441c3468ac7268d⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified14 : cubeModes.m295260.check models[7]! input14 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix02121.fits (by decide +kernel)

def input15 : Chunk := ⟨0,
      wordBlock 24 37 0x8e8dc0a333110e46a1113a62ab7962d5b212ec54251ed6553564b5998c45a06735a364a622b0d7468947601ae7621b186bc96875acb875adc94ec94972381a86d25b8344ab900f3c0c653c1a321c43696cc5321cc815dccc16a2d5b1c5a367162c882705a6194ecaaa32441c4368a⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified15 : cubeModes.m238398.check models[7]! input15 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix021111.fits (by decide +kernel)

def input16 : Chunk := ⟨0,
      wordBlock 24 24 0x2cc56a2ccb184d0d655916705918dc61ab257191ae9623b1962ca89a0acbba9444bab0f1bab442c3464bcf530128eb1c51567161aa6175e882863caaaacd13c3468ac7268dcf5304⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified16 : cubeModes.m120300.check models[7]! input16 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix02112.fits (by decide +kernel)

def input17 : Chunk := ⟨0,
      wordBlock 24 37 0x2d5b2151ed6a53564b5998c45a364a622b0d629894629896706a4a7468947601ae86bc96875acb875adc94ec94972381a11ca6a3444aa3444ba83d21a86d25b8344ab900f3b910dcc0c653c1a321c1a325c43696c45694cc5321cc815dccc16a2d5b1c5a367162c882705a6194ecaa⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified17 : cubeModes.m80934.check models[7]! input17 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix021111.fits (by decide +kernel)

def input18 : Chunk := ⟨0,
      wordBlock 24 39 0x6356a08e8dc1153b129eb252ab7b12d0b252d5b2151ed6a53564b5a06735a364a622b0d629896705a4b706a4a7601ae7621b186bc96875adc948cae94ec94a11ca6a3444ba83d21a86d25b900f3b910dcc0c653c1a325c43696c45694cc815dccc16a62c882705a61a32441a86d14c19304c4368a⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified18 : cubeModes.m185910.check models[7]! input18 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix021111.fits (by decide +kernel)

def input19 : Chunk := ⟨0,
      wordBlock 24 36 0x6254d08c8d31113a62ab7b12d5b212ec54251ed6551ed6a5998c45a364a629894629896705a4b7468947601ae86bc96875acb875adc94ec94a11ca6a3444aa83d21b8344ab900f3c1a321c43696cc5321cc815dccc16a2d5b1c705a6194ecaaa32441a86d14c19304c4368a⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified19 : cubeModes.m67812.check models[7]! input19 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix021111.fits (by decide +kernel)

def input20 : Chunk := ⟨0,
      wordBlock 24 23 0x2d53332ec33353544159946e5a046e62267172965674668a74668d76068d76268d86b88294889d97289da11b1cb83a61b83a66b91a66c0ccaac5aca5cc5d13cc5d14cccd13⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified20 : cubeModes.m10950.check models[7]! input20 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix02121.fits (by decide +kernel)

def input21 : Chunk := ⟨0,
      wordBlock 24 25 0x59167061ab2161ab257191ae75a88175e884962ca89a0a4ba29c96a2c442aab1b1c3464ac3464bcf530128eb1c515671619a6661aa61719a66863caaa2cd13aacd13c3468ac7268dcf5304⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified21 : cubeModes.m118842.check models[7]! input21 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix02112.fits (by decide +kernel)

def input22 : Chunk := ⟨0,
      wordBlock 24 24 0x3487964d0d655157b15918dc61ab2575a88175e884863d6a9a0acbaac0f3ba9444bab442c7215dcf530128eb1c51567161aa61719a6675e882863caaa29d14aacd13c3468acf5304⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified22 : cubeModes.m118356.check models[7]! input22 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix02112.fits (by decide +kernel)

def input23 : Chunk := ⟨0,
      wordBlock 24 25 0x1189c0223310224682556b1255adc25aae126b54226b69649e8c449ed254a37b14a3d2a4b478a6c5b216e0b0d90ea5c90ed5490ed6a929d54935a4bb46c94d886536c5b0bb50ca5d83656⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified23 : cubeModes.m354390.check models[7]! input23 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix02112.fits (by decide +kernel)

def input24 : Chunk := ⟨0,
      wordBlock 24 39 0xba346ec5a68dcec33306356a08e8dc1153b129eb252ab7962ab7b12d0b1d2ec54251ed6551ed6a53564b5998c45a06735a364a622b0d629884629896706a4a7468947601ae7621b186bc96875adc948cae972381a11ca6a34442a3444ba83d21b900f3b910dcc0c653c1a325705a61a86d14c4368a⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified24 : cubeModes.m236292.check models[7]! input24 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix021111.fits (by decide +kernel)

def input25 : Chunk := ⟨0,
      wordBlock 24 38 0x6356a08e8dc1153b129eb252ab7962ab7b12d5b212ec54251ed6551ed6a53564b5a06735a364a622b0d629884629894629896705a4b706a4a7601ae7621b186bc96875acb875adc948c9694ec94a11ca6a3444aa3444ba83d21b900f3b910dcc0c653c45694cc815d705a61a86d14c4368a⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified25 : cubeModes.m179430.check models[7]! input25 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix021111.fits (by decide +kernel)

def input26 : Chunk := ⟨0,
      wordBlock 24 35 0x2ab7962ab7b12d0b252ec54251ed6551ed6a53564b5a0673629884705a4b7468947601ae7621b186bc96875acb875adc94ec94972381a3444aa86d25b8344ab900f3b910dcc1a301c1a325c43696cc5321cc815dccc16a2d5b1c705a6194ecaaa32441a86d14c4368a⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified26 : cubeModes.m236238.check models[7]! input26 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix021111.fits (by decide +kernel)

def input27 : Chunk := ⟨0,
      wordBlock 24 21 0x6226b1706794869d5494e89d97289d98881da11a5cab219dab4b0ab83ae1c1aca1c45d61c590eec5ad61cc5d6105115c0a20f110c1aa3552334e342ecc3d61⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified27 : cubeModes.m50302.check models[7]! input27 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix01212.fits (by decide +kernel)

def input28 : Chunk := ⟨0,
      wordBlock 24 56 0x9ac2339b4acaa8ed2aa901b5a9ed2aab454bb838d6b9946eba042eba346ebb2448bb540bc438d6c4a690c4c16bc62171c63171c6b0f2c6b6b1cc5654cc881eccc690cd0333cd5233cd9320cde16cce0333cec233cec3330558990558d90a33320a33b210e46c2ac7b23506b53507b54e0d2b4e0d6b519d6c51ed6c622b0862989062c8907601b57621b5872ad9988a5e988adea11ca0a11d20a32448a34448b900dec0c650c1a320⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified28 : cubeModes.m88210.check models[7]! input28 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input29 : Chunk := ⟨1,
      wordBlock 24 60 0xa96d22b8846eb9081db950f1b9942eba042eba30f1ba346ebb30dabb3406bb40dac1a0e9c226b1c29674c2c333c4c0eac5a8c1c5e0eac630f1c6b171cc5654cc819dccd169cd0173cd0333cd5333cdc203cdd303ce033306256906356908c8da08e8da1113b41153b429eae22ec4032ec54335a40535e4054f48034f580353578c5998c6705a4c706a4c7291747291b486bc9186bd519722059723859a92069ab206a83d22a86d22ab40daab419ac45691c5a169⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified29 : cubeModes.m88210.check models[7]! input29 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def groups : List ChunkGroup := [⟨cubeModes.m178044,[input0]⟩,⟨cubeModes.m177558,[input1]⟩,⟨cubeModes.m242790,[input2]⟩,⟨cubeModes.m185928,[input3]⟩,⟨cubeModes.m67830,[input4]⟩,⟨cubeModes.m28464,[input5]⟩,⟨cubeModes.m15342,[input6]⟩,⟨cubeModes.m66372,[input7]⟩,⟨cubeModes.m65886,[input8]⟩,⟨cubeModes.m354408,[input9]⟩,⟨cubeModes.m236310,[input10]⟩,⟨cubeModes.m196944,[input11]⟩,⟨cubeModes.m183822,[input12]⟩,⟨cubeModes.m183768,[input13]⟩,⟨cubeModes.m295260,[input14]⟩,⟨cubeModes.m238398,[input15]⟩,⟨cubeModes.m120300,[input16]⟩,⟨cubeModes.m80934,[input17]⟩,⟨cubeModes.m185910,[input18]⟩,⟨cubeModes.m67812,[input19]⟩,⟨cubeModes.m10950,[input20]⟩,⟨cubeModes.m118842,[input21]⟩,⟨cubeModes.m118356,[input22]⟩,⟨cubeModes.m354390,[input23]⟩,⟨cubeModes.m236292,[input24]⟩,⟨cubeModes.m179430,[input25]⟩,⟨cubeModes.m236238,[input26]⟩,⟨cubeModes.m50302,[input27]⟩,⟨cubeModes.m88210,[input28]⟩,⟨cubeModes.m88210,[input29]⟩]

theorem checked : groups.all (fun g => g.check models[7]!) = true := by
  simp [groups,ChunkGroup.check,verified0,verified1,verified2,verified3,verified4,verified5,verified6,verified7,verified8,verified9,verified10,verified11,verified12,verified13,verified14,verified15,verified16,verified17,verified18,verified19,verified20,verified21,verified22,verified23,verified24,verified25,verified26,verified27,verified28,verified29]

theorem span178044 : cubeModes.m178044.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input0 verified0)

theorem span177558 : cubeModes.m177558.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input1 verified1)

theorem span242790 : cubeModes.m242790.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input2 verified2)

theorem span185928 : cubeModes.m185928.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input3 verified3)

theorem span67830 : cubeModes.m67830.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input4 verified4)

theorem span28464 : cubeModes.m28464.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input5 verified5)

theorem span15342 : cubeModes.m15342.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input6 verified6)

theorem span66372 : cubeModes.m66372.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input7 verified7)

theorem span65886 : cubeModes.m65886.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input8 verified8)

theorem span354408 : cubeModes.m354408.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input9 verified9)

theorem span236310 : cubeModes.m236310.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input10 verified10)

theorem span196944 : cubeModes.m196944.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input11 verified11)

theorem span183822 : cubeModes.m183822.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input12 verified12)

theorem span183768 : cubeModes.m183768.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input13 verified13)

theorem span295260 : cubeModes.m295260.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input14 verified14)

theorem span238398 : cubeModes.m238398.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input15 verified15)

theorem span120300 : cubeModes.m120300.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input16 verified16)

theorem span80934 : cubeModes.m80934.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input17 verified17)

theorem span185910 : cubeModes.m185910.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input18 verified18)

theorem span67812 : cubeModes.m67812.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input19 verified19)

theorem span10950 : cubeModes.m10950.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input20 verified20)

theorem span118842 : cubeModes.m118842.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input21 verified21)

theorem span118356 : cubeModes.m118356.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input22 verified22)

theorem span354390 : cubeModes.m354390.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input23 verified23)

theorem span236292 : cubeModes.m236292.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input24 verified24)

theorem span179430 : cubeModes.m179430.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input25 verified25)

theorem span236238 : cubeModes.m236238.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input26 verified26)

theorem span50302 : cubeModes.m50302.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input27 verified27)

theorem span88210 : cubeModes.m88210.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input28 verified28).append (ModeRow.Span.leaf input29 verified29))

end Seven.GateBits.cubeRows28
