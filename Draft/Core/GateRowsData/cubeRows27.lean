module

public import Draft.Core.GateRowsData.Suffix021111
public import Draft.Core.GateRowsData.Suffix02112
public import Draft.Core.GateRowsData.Suffix02121
public import Draft.Core.GateRowsData.Suffix02211
public import Draft.Core.GateRowsData.Suffix0222
public import Draft.Core.GateRowsData.cubeModes
public import Draft.Core.GateBlockSpan

@[expose] public section

/-! # Checked boundary blocks for the cube elementary gate -/

namespace Seven.GateBits.cubeRows27

def input0 : Chunk := ⟨0,
      wordBlock 24 24 0xa32441c1930400c8980118980224682556b125aae126b69649ed2549ed2a4a3d2a4b478a90ed6a929d54935a4b935a5cb46c94d8364a6c5b0b6e0b0bb46ca5b50ca5d83656d88656⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified0 : cubeModes.m360942.check models[7]! input0 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix02112.fits (by decide +kernel)

def input1 : Chunk := ⟨0,
      wordBlock 24 41 0xc5a68dcdd304cec33306356a08e8dc1153b129eb252ab7962ab7b12d0b1d2ec54251ed6553564b5998c45a0673622b0d6298946298967601ae86bc96875acb875adc948cae94ec94a3444aa3444bb900f3b910dcc0c653c1a321c1a325cc5321cc815dccc16a2d5b1c5a3671705a61a32441a86d14c19304c4368a⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified1 : cubeModes.m242844.check models[7]! input1 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix021111.fits (by decide +kernel)

def input2 : Chunk := ⟨0,
      wordBlock 24 24 0xc8980113300223300224682556b1255adc26b54226b69649e8c449ed254a37b14a3d2a6c5b2190ed6a935a4b935a5cb46c94d8364a6c5b0b6e0b0bb46ca5b50ca5d83656d88656⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified2 : cubeModes.m356568.check models[7]! input2 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix02112.fits (by decide +kernel)

def input3 : Chunk := ⟨0,
      wordBlock 24 36 0x6356a08e8dc0a33b110e46a1113a61153a129eb252ab7962ab7b12d5b212ec54251ed6551ed6a53564b5998c45a064b629884629896705a4b7468947601ae86bc96875acb875adc972381a34442a86d25b8344ab900f3c1a301c43696cc5321cc815d2d5b1c5a367194ecaa⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified3 : cubeModes.m238470.check models[7]! input3 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix021111.fits (by decide +kernel)

def input4 : Chunk := ⟨0,
      wordBlock 24 26 0x2ccb1834879634e6944d5d215916705918dc7191ae71e16a75e8849623b19a0acbaac0f3bab0f1bab442c7215dc750dccf530128eb1c515671719a6675e882863caaaacd13bab441c7268dcf5304⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified4 : cubeModes.m120372.check models[7]! input4 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix02112.fits (by decide +kernel)

def input5 : Chunk := ⟨0,
      wordBlock 24 36 0x6254d06356a08c8d308e8dc1113a61153b12ab7962ab7b151ed6551ed6a5998c4705a4b7468947601ae7621b1875acb875adc948c96972381a3444ba83d21a86d25b8344ab900f3b910dcc0c653c1a321c1a325cc815dccc16a2d5b1c5a367162c88294ecaaa32441a86d14⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified5 : cubeModes.m199104.check models[7]! input5 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix021111.fits (by decide +kernel)

def input6 : Chunk := ⟨0,
      wordBlock 24 40 0x2d5b212ec54253564b5998c45a364a622b0d629884629896705a4b706a4a7468947601ae7621b186bc96875acb875adc948c9694ec94972381a11ca6a3444ba83d21a86d25b8344ab900f3b910dcc0c653c1a301c1a325c43696c45694cc815dccc16a5a367162c882705a61a32441a86d14c19304c4368a⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified6 : cubeModes.m81006.check models[7]! input6 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix021111.fits (by decide +kernel)

def input7 : Chunk := ⟨0,
      wordBlock 24 24 0xb900f3cc815dccc16a62c882705a61a32441a86d14c193040518980518dc0a233029ab253557b14e3d6a53464b59e8c4745894869c9697538198eadcb8644acc3321a10ca5c08656⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified7 : cubeModes.m41640.check models[7]! input7 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix02112.fits (by decide +kernel)

def input8 : Chunk := ⟨0,
      wordBlock 24 37 0x8e8dc10e56a1153a129eb252ab7b151ed6a53564b5a064b5a364a629884629896706a4a7601ae7621b186bc96875acb875adc948c96972381a11ca6a3444aa83d21b900f3c1a321c1a325c43696c45694cc815d2d5b1c5a367162c882705a6194ecaaa32441a86d14c19304c4368a⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified8 : cubeModes.m185982.check models[7]! input8 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix021111.fits (by decide +kernel)

def input9 : Chunk := ⟨0,
      wordBlock 24 38 0x2d0b252d5b2151ed6a53564b5998c45a06735a364a622b0d629884629896706a4a7468947601ae7621b186bc96875adc94ec94972381a11ca6a34442a83d21a86d25b8344ab900f3b910dcc0c653c1a301c1a321c1a325c45694cc5321cc815dccc16a2d5b1c705a6194ecaaa32441c4368a⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified9 : cubeModes.m67884.check models[7]! input9 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix021111.fits (by decide +kernel)

def input10 : Chunk := ⟨0,
      wordBlock 24 36 0x2ec54253564b5998c45a06735a364a622b0d629884629894629896705a4b7601ae7621b186bc96875adc948cae94ec94972381a3444aa83d21a86d25b900f3b910dcc0c653c1a301c1a321c43696c45694cc815dccc16a2d5b1c5a367162c88294ecaaa32441c19304c4368a⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified10 : cubeModes.m28518.check models[7]! input10 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix021111.fits (by decide +kernel)

def input11 : Chunk := ⟨0,
      wordBlock 24 21 0xc19304c4368a2ed5443527b14e4d6a59b8c172d1b174089686dd54976382989adcab60dcb8044bc5b16acc032505289d0a433310946e624b0ba12ca5c09656⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified11 : cubeModes.m15396.check models[7]! input11 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix02112.fits (by decide +kernel)

def input12 : Chunk := ⟨0,
      wordBlock 24 24 0x29e3042d03332d53332ec33353544159946e5a046e5a346e62267172965674668a76068d76268d86b88294889d97289da11b1cab4b0bb83a61b91a66c0ccaac5aca5cc5d13cccd13⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified12 : cubeModes.m11022.check models[7]! input12 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix02121.fits (by decide +kernel)

def input13 : Chunk := ⟨0,
      wordBlock 24 45 0x29eb252ab7962ab7b12d0b252d5b212ec54251ed6551ed6a53564b5998c45a064b622b0d629884629896705a4b706a4a7468947601ae7621b186bc96875acb875adc948c96a11ca6a34442a3444ba83d21a86d25b8344ab900f3b910dcc0c653c1a301c1a325c43696c45694cc5321cc815dccc16a2d5b1c5a3671705a6194ecaaa86d14c4368a⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified13 : cubeModes.m237012.check models[7]! input13 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix021111.fits (by decide +kernel)

def input14 : Chunk := ⟨0,
      wordBlock 24 31 0x4d5d215916705918dc61a8817191ae71e16a75e1aa75e884863cae863d6a9623b1962ca89a0a4b9a0acba29444a2c442aac0f3bab0f1bab442c34302c3464bc7215dc750dccf530128eb1c515671619a66a29d14a2cd13bab441c3268d⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified14 : cubeModes.m118914.check models[7]! input14 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix02112.fits (by decide +kernel)

def input15 : Chunk := ⟨0,
      wordBlock 24 37 0xcec33306254d08c8d310e56a1113a61153b12ab7962ab7b12d5b212ec54251ed6551ed6a53564b5998c45a364a706a4a7601ae7621b186bc96875acb875adc94ec94972381a83d21b900f3cc5321cc815dccc16a2d5b1c5a367162c882705a6194ecaaa32441a86d14c19304c4368a⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified15 : cubeModes.m79548.check models[7]! input15 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix021111.fits (by decide +kernel)

def input16 : Chunk := ⟨0,
      wordBlock 24 38 0x6356a08e8dc1153b129eb252ab7b12d5b2151ed6551ed6a5a064b5a06735a364a629894705a4b706a4a7468947601ae86bc96875acb875adc948c96972381a11ca6a3444ba86d25b8344ab900f3c1a301c1a321c43696c45694cc5321cc815dccc16a2d5b1c62c88294ecaaa32441c19304⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified16 : cubeModes.m184524.check models[7]! input16 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix021111.fits (by decide +kernel)

def input17 : Chunk := ⟨0,
      wordBlock 24 39 0x5589c0a333110e46a10e56a1153b12ab7b12d0b1d2d5b212ec54251ed6551ed6a5998c45a06735a364a622b0d629894629896705a4b706a4a7468947601ae7621b186bc96875acb875adc948cae94ec94972381a11ca6a3444ba83d21a86d25b900f3c0c653c1a301c1a325c43696cc815dccc16a⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified17 : cubeModes.m66426.check models[7]! input17 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix021111.fits (by decide +kernel)

def input18 : Chunk := ⟨0,
      wordBlock 24 41 0x2ab7b12d0b252d5b2151ed6551ed6a53564b5a06735a364a622b0d629896705a4b706a4a7468947601ae7621b186bc96875acb875adc94ec94972381a34442a3444ba86d25b8344ab900f3b910dcc1a321c43696c45694cc5321cc815dccc16a2d5b1c5a367162c882705a6194ecaaa32441a86d14c19304c4368a⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified18 : cubeModes.m9564.check models[7]! input18 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix021111.fits (by decide +kernel)

def input19 : Chunk := ⟨0,
      wordBlock 24 41 0xc1a68dc2c333c5a68dce0333cec33306254d06356a08c8d308e8dc0a333110e46a1153a12ab7962ec54251ed6551ed6a53564b5a364a629884705a4b7468947601ae875acb875adc948cae972381a11ca6a86d25b8344ab900f3b910dcc1a325cc5321cc815dccc16a2d5b1c62c882705a61a32441a86d14c4368a⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified19 : cubeModes.m236526.check models[7]! input19 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix021111.fits (by decide +kernel)

def input20 : Chunk := ⟨0,
      wordBlock 24 25 0x34879634e6944d0d654d5d215918dc75e1aa75e884863d6a9623b19a0acb9a3a4aaac0f3bab442c7215dcf515ccf530128eb1c515671719a6675e882863caaaacd13bab441c7268dcf5304⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified20 : cubeModes.m118428.check models[7]! input20 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix02112.fits (by decide +kernel)

def input21 : Chunk := ⟨0,
      wordBlock 24 38 0xcde304cec33306254d08c8d31113a61153a12ab7962d5b212ec54251ed655998c45a364a622b0d6298847468947601ae7621b1875acb948c96972381a83d21a86d25b8344ab900f3c0c653c1a325c45694cc5321cc815dccc16a2d5b1c62c882705a6194ecaaa32441a86d14c19304c4368a⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified21 : cubeModes.m79062.check models[7]! input21 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix021111.fits (by decide +kernel)

def input22 : Chunk := ⟨0,
      wordBlock 24 43 0x6356a08e8dc1153b129eb252ab7962ab7b12d0b1d2d0b252d5b212ec54251ed6553564b5998c45a06735a364a622b0d629884629896705a4b7468947601ae7621b186bc96875acb875adc948c96948cae94ec94972381a34442a3444ba86d25b8344ab900f3b910dcc1a301c1a325c43696cc815dccc16a705a61a86d14c4368a⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified22 : cubeModes.m184038.check models[7]! input22 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix021111.fits (by decide +kernel)

def input23 : Chunk := ⟨0,
      wordBlock 24 38 0x2ab7962ab7b12d5b2151ed6551ed6a5998c45a364a622b0d629884629896705a4b7468947601ae7621b1875acb875adc948c9694ec94972381a3444aa3444ba86d25b8344ab900f3c0c653c1a301c1a325c43696c45694cc5321cc815dccc16a2d5b1c62c882705a6194ecaaa32441a86d14⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified23 : cubeModes.m65940.check models[7]! input23 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix021111.fits (by decide +kernel)

def input24 : Chunk := ⟨0,
      wordBlock 24 37 0x10e46a1113a61153a12ab7b12d5b2151ed655998c45a364a622b0d629894629896706a4a7601ae875acb875adc972381a3444aa3444ba83d21b8344ab900f3b910dcc0c653c1a301c1a321c43696c45694cc5321cc815d2d5b1c5a367162c882705a6194ecaaa32441a86d14c19304⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified24 : cubeModes.m9078.check models[7]! input24 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix021111.fits (by decide +kernel)

def input25 : Chunk := ⟨0,
      wordBlock 24 17 0x6c5b0bb46ca5b50ca5b83441d83656d8865600c44b01189602232102232525569426b56a49e8dc4a3d216e0b2590ea4a9353b1⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified25 : cubeModes.m354462.check models[7]! input25 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix0222.fits (by decide +kernel)

def input26 : Chunk := ⟨0,
      wordBlock 24 24 0x558d40a33a10a33a610e54a10e54d2ec56a3507964e0d655998dc7291ae86bcae9723b1988acbab40f3c5a15d29eb1c535671622a6174688286bcaaa11d14b83441c0c68acc5304⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified26 : cubeModes.m236364.check models[7]! input26 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix02211.fits (by decide +kernel)

def input27 : Chunk := ⟨0,
      wordBlock 24 26 0x705a61a86d14c4368a0558d40a33a110e54a10e54d2ec56a3507964e0d655998dc622b257291ae74688486bcaeab40f3b83442c5a15dcc530129eb1c535671622a6174688286bcaaa11d14c0c68a⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified27 : cubeModes.m196998.check models[7]! input27 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix02211.fits (by decide +kernel)

def input28 : Chunk := ⟨0,
      wordBlock 24 24 0xa33a110e54a10e54d29eb1d2ec56a3507964e0d655998dc622b257291ae86bcae9723b1988acbab40f3c5a15d29eb1c535671622a6174688286bcaaa11d14b83441c0c68acc5304⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified28 : cubeModes.m183876.check models[7]! input28 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix02211.fits (by decide +kernel)

def input29 : Chunk := ⟨0,
      wordBlock 24 23 0xa86d14c4368a0558d40a33a12ec56a3507964e0d655356735998dc7291ae74688486bcae9723b1988acba11c96ab40f3b83442c5a15dcc530129eb1c535671622a61c0c68a⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified29 : cubeModes.m179502.check models[7]! input29 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix02211.fits (by decide +kernel)

def groups : List ChunkGroup := [⟨cubeModes.m360942,[input0]⟩,⟨cubeModes.m242844,[input1]⟩,⟨cubeModes.m356568,[input2]⟩,⟨cubeModes.m238470,[input3]⟩,⟨cubeModes.m120372,[input4]⟩,⟨cubeModes.m199104,[input5]⟩,⟨cubeModes.m81006,[input6]⟩,⟨cubeModes.m41640,[input7]⟩,⟨cubeModes.m185982,[input8]⟩,⟨cubeModes.m67884,[input9]⟩,⟨cubeModes.m28518,[input10]⟩,⟨cubeModes.m15396,[input11]⟩,⟨cubeModes.m11022,[input12]⟩,⟨cubeModes.m237012,[input13]⟩,⟨cubeModes.m118914,[input14]⟩,⟨cubeModes.m79548,[input15]⟩,⟨cubeModes.m184524,[input16]⟩,⟨cubeModes.m66426,[input17]⟩,⟨cubeModes.m9564,[input18]⟩,⟨cubeModes.m236526,[input19]⟩,⟨cubeModes.m118428,[input20]⟩,⟨cubeModes.m79062,[input21]⟩,⟨cubeModes.m184038,[input22]⟩,⟨cubeModes.m65940,[input23]⟩,⟨cubeModes.m9078,[input24]⟩,⟨cubeModes.m354462,[input25]⟩,⟨cubeModes.m236364,[input26]⟩,⟨cubeModes.m196998,[input27]⟩,⟨cubeModes.m183876,[input28]⟩,⟨cubeModes.m179502,[input29]⟩]

theorem checked : groups.all (fun g => g.check models[7]!) = true := by
  simp [groups,ChunkGroup.check,verified0,verified1,verified2,verified3,verified4,verified5,verified6,verified7,verified8,verified9,verified10,verified11,verified12,verified13,verified14,verified15,verified16,verified17,verified18,verified19,verified20,verified21,verified22,verified23,verified24,verified25,verified26,verified27,verified28,verified29]

theorem span360942 : cubeModes.m360942.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input0 verified0)

theorem span242844 : cubeModes.m242844.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input1 verified1)

theorem span356568 : cubeModes.m356568.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input2 verified2)

theorem span238470 : cubeModes.m238470.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input3 verified3)

theorem span120372 : cubeModes.m120372.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input4 verified4)

theorem span199104 : cubeModes.m199104.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input5 verified5)

theorem span81006 : cubeModes.m81006.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input6 verified6)

theorem span41640 : cubeModes.m41640.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input7 verified7)

theorem span185982 : cubeModes.m185982.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input8 verified8)

theorem span67884 : cubeModes.m67884.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input9 verified9)

theorem span28518 : cubeModes.m28518.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input10 verified10)

theorem span15396 : cubeModes.m15396.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input11 verified11)

theorem span11022 : cubeModes.m11022.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input12 verified12)

theorem span237012 : cubeModes.m237012.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input13 verified13)

theorem span118914 : cubeModes.m118914.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input14 verified14)

theorem span79548 : cubeModes.m79548.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input15 verified15)

theorem span184524 : cubeModes.m184524.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input16 verified16)

theorem span66426 : cubeModes.m66426.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input17 verified17)

theorem span9564 : cubeModes.m9564.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input18 verified18)

theorem span236526 : cubeModes.m236526.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input19 verified19)

theorem span118428 : cubeModes.m118428.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input20 verified20)

theorem span79062 : cubeModes.m79062.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input21 verified21)

theorem span184038 : cubeModes.m184038.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input22 verified22)

theorem span65940 : cubeModes.m65940.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input23 verified23)

theorem span9078 : cubeModes.m9078.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input24 verified24)

theorem span354462 : cubeModes.m354462.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input25 verified25)

theorem span236364 : cubeModes.m236364.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input26 verified26)

theorem span196998 : cubeModes.m196998.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input27 verified27)

theorem span183876 : cubeModes.m183876.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input28 verified28)

theorem span179502 : cubeModes.m179502.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input29 verified29)

end Seven.GateBits.cubeRows27
