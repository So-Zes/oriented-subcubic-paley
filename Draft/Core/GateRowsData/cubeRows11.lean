module

public import Draft.Core.GateRowsData.Suffix012111
public import Draft.Core.GateRowsData.Suffix01212
public import Draft.Core.GateRowsData.Suffix01221
public import Draft.Core.GateRowsData.Suffix02111
public import Draft.Core.GateRowsData.Suffix021111
public import Draft.Core.GateRowsData.Suffix02112
public import Draft.Core.GateRowsData.Suffix02121
public import Draft.Core.GateRowsData.cubeModes
public import Draft.Core.GateBlockSpan

@[expose] public section

/-! # Checked boundary blocks for the cube elementary gate -/

namespace Seven.GateBits.cubeRows11

def input0 : Chunk := ⟨0,
      wordBlock 24 24 0x29aae12ec55353478a5998e672918472c1737458137468a5869d5497238dab219dab4182b83456b8640dc590eec5a141cc3226cc530b0518e60a238d10c55372c182ab20c1c59144⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified0 : cubeModes.m41616.check models[7]! input0 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix01212.fits (by decide +kernel)

def input1 : Chunk := ⟨0,
      wordBlock 24 43 0x5a38ee70618d7061a5729194729a5676218d76288d7628b1875d4b94e39d94ec9d972c81972c9d9a9a449ab2169abad6a1145ca11466a32c8da34d0ba861a5ab4d02b830d6b910e6c0c32ac1966ec1a6a5c4514bc45153c5a681c5a6a5ccc153ccc313ccc32a2ec5535998e67291847468a597238dab4182b83456c5a141cc530b⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified1 : cubeModes.m185958.check models[7]! input1 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix012111.fits (by decide +kernel)

def input2 : Chunk := ⟨0,
      wordBlock 24 41 0x51e7a55a38ee70514b705153729a5676218d76288d7628b1875d4b94e39d94ec9d9a92169a9a449abad6a1145ca32c9da34d02a34d0ba830d6a8618da861a5ab418ab910e6b9145cb91466c0c32ac1a681c430e6c5a6a5ccc153ccc313ccc32a2ec5535998e67291847468a597238dab4182b83456c5a141cc530b⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified2 : cubeModes.m28494.check models[7]! input2 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix012111.fits (by decide +kernel)

def input3 : Chunk := ⟨0,
      wordBlock 24 24 0xb15d73d0e79dd4e69dd9922e25a54125aae12ec5534b478a4b48c25998e66c5b0b6ec1737468a5929384929d5497220db46ca5b7219db7240db83456c5a141cc520bd990eed99226⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified3 : cubeModes.m355086.check models[7]! input3 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix01212.fits (by decide +kernel)

def input4 : Chunk := ⟨0,
      wordBlock 24 41 0x76218d76288d872ac1875d4b94ec9d9a9a449ab2169aba56a1145ca11466a32c9da34d02a34d0ba830d6ab4d0bb830e6b9145cc0c313c1966ec1a681c430d6c4514bc5a161c5a6a5ccc153ccc213ccc32a2ec4132ec5535998265998e67291447291847468257468a597238dab40c2b83456c5a0c1cc520bcc530b⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified4 : cubeModes.m236988.check models[7]! input4 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix012111.fits (by decide +kernel)

def input5 : Chunk := ⟨0,
      wordBlock 24 19 0x4d5d73515d7359165c5918e6619a6e61a8a5719144719184719a6e862d7196220da29456a2cd33aac0c2aacd33bab416c3269dc72141cf520b⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified5 : cubeModes.m118890.check models[7]! input5 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix01212.fits (by decide +kernel)

def input6 : Chunk := ⟨0,
      wordBlock 24 45 0x729a5694ec9da1145ca11466a32c8da32c9da34d0ba830d6a8618da861a5ab4d02ab4d0bb830d6b830e6b9145cb91466c0c313c0c32ac19666c1966ec1a681c1a6a5c430d6c430e6c4514bc45153c5a681c5a6a5cc514bcc5153ccc313ccc32a2ec4132ec5535998267291447291847468257468a597220d97238db83456c5a0c1cc520bcc530b⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified6 : cubeModes.m197622.check models[7]! input6 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix012111.fits (by decide +kernel)

def input7 : Chunk := ⟨0,
      wordBlock 24 40 0x729a5676288d872ac1972c819a9ad69aba56a32c8da32c9da34d0ba8618da861a5ab4d02ab4d0bb830e6b9145cc0c313c0c32ac19644c19666c1966ec1a681c1a6a5c430e6c45153c5a6a5cc514bcc5313ccc32a2ec4132ec5535998265998e67291447468257468a597220dab40c2b83416c5a0c1cc530b⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified7 : cubeModes.m79524.check models[7]! input7 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix012111.fits (by decide +kernel)

def input8 : Chunk := ⟨0,
      wordBlock 24 24 0x2ec55353478a5998e672c1737468257468a5869d5497238dab219db83416b83456b8640dc590eecc3226cc520bcc530b0518e60a238d10c5532eb41659e82572c182ab20c1c59144⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified8 : cubeModes.m40158.check models[7]! input8 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix01212.fits (by decide +kernel)

def input9 : Chunk := ⟨0,
      wordBlock 24 46 0x729a5676218d86bad6875d4b94ec9d9a9a449ab2169aba56a1145ca11466a32c81a32c9da34d02a34d0ba830d6a8618da861a5ab418aab4d02b830d6b830e6b83426b910e6b91426b9145cc0c313c0c32ac19644c19666c1966ec1a681c1a6a5c430d6c430e6c4514bc45153c5a6a5cc5313ccc153ccc213ccc32a7468a597220dab40c2c5a0c1cc520b⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified9 : cubeModes.m184500.check models[7]! input9 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix012111.fits (by decide +kernel)

def input10 : Chunk := ⟨0,
      wordBlock 24 43 0x76218d76280d76288d875d4b94e39d94ec9d9a9a449ab2169aba569abad6a1145ca32c9da861a5ab418aab4d02ab4d0bb830e6b83466b910e6b91426c0c32ac19644c19666c1a6a5c430d6c45153c5a681c5a6a5ccc153ccc213ccc3132ec4132ec5535998265998e67291447468a597220dab40c2b83416b83456c5a141cc530b⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified10 : cubeModes.m66402.check models[7]! input10 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix012111.fits (by decide +kernel)

def input11 : Chunk := ⟨0,
      wordBlock 24 42 0x535d4b5a38ee76218d86bad694e39d94ec9d9aba56a1145ca11466a830e6a8618da861a5ab4d02ab4d0bb91466c0c313c0c32ac19666c1966ec1a681c1a6a5c430d6c430e6c4514bc45153c5a161c5a681c5a6a5cc5153ccc153ccc213ccc32a2ec4132ec5535998e672914474682597220d97238db83416c5a0c1cc530b⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified11 : cubeModes.m27036.check models[7]! input11 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix012111.fits (by decide +kernel)

def input12 : Chunk := ⟨0,
      wordBlock 24 19 0xab619dcc530b0528e10a438a10955429baee2ed4132ed55335269d4e4d334e4d7353679d59b826624b2a86dd7397620d989a6ea12cb1c0965c⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified12 : cubeModes.m13914.check models[7]! input12 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix01212.fits (by decide +kernel)

def input13 : Chunk := ⟨0,
      wordBlock 24 43 0x5a38ee70514b729a5676288d7628b194e39d94ec9d972c8d9a9ad69ab2169aba56a11466a32c9da861a5ab4d02ab4d0bb83466b910e6b91426b9145cc0c32ac1966ec1a681c1a6a5c430d6c430e6c45153cc514bccc213ccc32a2ec4132ec5535998267291447291847468257468a597238dab40c2b83416b83456c5a141cc530b⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified13 : cubeModes.m9540.check models[7]! input13 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix012111.fits (by decide +kernel)

def input14 : Chunk := ⟨0,
      wordBlock 24 23 0x6346e08e89d11533335a5416298167468a576217197238d9a9384a3240da86ca5ab40c2ab4182b83416b83456b9119cc19226c1a225c43656c5a141cc520bcc530bccc0ea⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified14 : cubeModes.m8082.check models[7]! input14 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix01221.fits (by decide +kernel)

def input15 : Chunk := ⟨0,
      wordBlock 24 42 0x76288d7628b186bad697221d9a9a449abad6a1145ca11466a32c81a32c9da34d02a34d0ba8618da861a5ab4d0bb83466c0c313c0c32ac19644c1966ec1a681c1a6a5c430d6c4514bc45153c5a681c5a6a5cc5313ccc213ccc32a2ec5535998265998e672918474682597220d97238dab40c2b83416c5a141cc520bcc530b⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified15 : cubeModes.m197136.check models[7]! input15 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix012111.fits (by decide +kernel)

def input16 : Chunk := ⟨0,
      wordBlock 24 40 0x535d4b729a5676280d7628b194e39d94ec9d972c8d972c9d9a9a449a9ad69aba56a11466a32c81a34d02a34d0ba830d6a8618da861a5b9145cc0c313c1966ec1a681c1a6a5c430d6c430e6c4514bcc5213ccc153ccc313ccc32a2ec5535998265998e67291447468a597220dab40c2b83416c5a141cc530b⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified16 : cubeModes.m79038.check models[7]! input16 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix012111.fits (by decide +kernel)

def input17 : Chunk := ⟨0,
      wordBlock 24 20 0xa15d33c0e69d29aae153478a5998e67458137468a5869d54ab219dab40c2b8640dc5a0c1c5a141cc32260a238d10c5532eb41659e82597520bc59144⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified17 : cubeModes.m39672.check models[7]! input17 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix01212.fits (by decide +kernel)

def input18 : Chunk := ⟨0,
      wordBlock 24 43 0x5a38ee76218d86bad6872d41875d4b94e39d94ec9d9a9a449ab2169aba569abad6a1145ca32c9da34d02a34d0ba8618da861a5ab40cab910e6b91426c0c32ac19666c1966ec1a6a5c430d6c4514bc45153c5a161c5a681c5a6a5ccc3132ec5535998265998e67291847468257468a597238dab40c2b83416c5a141cc520bcc530b⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified18 : cubeModes.m184014.check models[7]! input18 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix012111.fits (by decide +kernel)

def input19 : Chunk := ⟨0,
      wordBlock 24 43 0x2d5b335a382e86bad6872d41875d4b94e21d94ec9d97239d972c9d9a9216a1145ca11466a8618da861a5ab4d02ab4d0bb91426b9145cc0c313c0c32ac1a681c1a6a5c430d6c430e6c4514bc45153c5a681c5a6a5cc5213ccc153ccc213ccc313ccc32a2ec5535998e67291447468257468a5ab40c2b83456c5a141cc520bcc530b⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified19 : cubeModes.m26550.check models[7]! input19 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix012111.fits (by decide +kernel)

def input20 : Chunk := ⟨0,
      wordBlock 24 41 0x86bad6872d41875d4b94e39d94ec9d9aba569abad6a1145ca34d02a8618da861a5ab4d02ab4d0bb830d6b910e6b91426b91466c0c32ac1966ec1a681c1a6a5c4514bc45153c5a161c5a681c5a6a5ccc213ccc313ccc32a2ec4135998e67291447291847468257468a597220dab40c2b83416b83456cc520bcc530b⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified20 : cubeModes.m7596.check models[7]! input20 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix012111.fits (by decide +kernel)

def input21 : Chunk := ⟨0,
      wordBlock 24 26 0x935d4bb15d73b7218dd4e79dd830e6d990e625a54125aae12ec5534b478a4b48c25998e66c5b0b6ec1736ec8137468a5929384929d5497238db46ca5b7219db83456c5a141cc530bd83656d99226⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified21 : cubeModes.m354438.check models[7]! input21 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix01212.fits (by decide +kernel)

def input22 : Chunk := ⟨0,
      wordBlock 24 43 0x5a38ee74688d76218d7628b186bad6872ac1875d4b94ec9d97239d9a92169a9a449ab2169abad6a11466a32c81a32c8da32c9da34d0ba830d6a8618db83466b910e6b9145cc19644c1966ec1a681c430e6c4514bc45153c5a6a5cc5313ccc153ccc313ccc32a2ec5535998e67291847468a597238dab4182b83456c5a141cc530b⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified22 : cubeModes.m196974.check models[7]! input22 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix012111.fits (by decide +kernel)

def input23 : Chunk := ⟨0,
      wordBlock 24 41 0x76218d7628b1872ac194ec9d9ab2169aba56a11466a32c81a32c8da32c9da34d0bab4d0bb830d6b910e6b9145cc0c313c0c32ac19644c19666c1a6a5c45153c5a681c5a6a5ccc153ccc313ccc32a2ec4132ec5535998265998e67291447291847468257468a597220d97238dab40c2b83456c5a0c1cc520bcc530b⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified23 : cubeModes.m178020.check models[7]! input23 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix012111.fits (by decide +kernel)

def input24 : Chunk := ⟨0,
      wordBlock 24 23 0x2ccb1834e42e4d581d59167071e1aa862ca89a3233aac0f1c7515ccf530228c794511d61619881619a6675a1aa862acaa2c444a2cd13aacd13ba90f1c32302c3268dcf415c⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified24 : cubeModes.m295506.check models[7]! input24 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix02121.fits (by decide +kernel)

def input25 : Chunk := ⟨0,
      wordBlock 24 19 0x72917374681686bd54972384ab419db8340bc4568dcc52252ec5445998c1622b0a6298817621aa872acaa11ca1a34444c1a302c5a0eaccc15c⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified25 : cubeModes.m61497.check models[7]! input25 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix02111.fits (by decide +kernel)

def input26 : Chunk := ⟨0,
      wordBlock 24 42 0x8acd13972a9d991a669a92f19a9c56a22d2aa3250ac0ca5cc6268dccc81305589d06354b08e8d60a333310e46e29eae129eae62ec54153578a53578d5998c2706a6686bd549ab233a83d13c4568dc5a0ee2ac794519d61622b0a6298817291717621aa972382a11ca1a34444ab419cb910f1c0c654c1a302c5a0eaccc15c⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified26 : cubeModes.m238644.check models[7]! input26 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix021111.fits (by decide +kernel)

def input27 : Chunk := ⟨0,
      wordBlock 24 23 0x972382b910f1c0c654c5a0eaccc15c04354b1053a534e42e4d581d591670962ca828c794511d61619881719a6675a1aa862acaa2c444aacd13ba90f1c32302c7268dcf415c⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified27 : cubeModes.m120546.check models[7]! input27 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix02112.fits (by decide +kernel)

def input28 : Chunk := ⟨0,
      wordBlock 24 40 0xb9942ebb240dc2c333cd9226cec233cec33310e46e1153a529eae12ab7942ec54135a42e4f481d51ed6153578a53578d5998c262c881706a6672917374681686bd54875aca9a9233a32444a83d13c19302c4568dc5a0ee622b0a6298817291717621aaa11ca1ab419cb910f1c0c654c1a302c5a0eaccc15c⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified28 : cubeModes.m81180.check models[7]! input28 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix021111.fits (by decide +kernel)

def input29 : Chunk := ⟨0,
      wordBlock 24 40 0x9a9c56a22d2aa3289dab450bc0ca5cc19881c5a2a5c6268dcec33310e46e1153a529eae129eae62ab7942ec54135e42e51ed6153578a53578d5998c262c881706a6672917386bd54875aca972384a32444a83d13ab419db8340bc19302cc5225519d61622b0a6298817621aa872acaa11ca1b910f1c0c654⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified29 : cubeModes.m68058.check models[7]! input29 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix021111.fits (by decide +kernel)

def groups : List ChunkGroup := [⟨cubeModes.m41616,[input0]⟩,⟨cubeModes.m185958,[input1]⟩,⟨cubeModes.m28494,[input2]⟩,⟨cubeModes.m355086,[input3]⟩,⟨cubeModes.m236988,[input4]⟩,⟨cubeModes.m118890,[input5]⟩,⟨cubeModes.m197622,[input6]⟩,⟨cubeModes.m79524,[input7]⟩,⟨cubeModes.m40158,[input8]⟩,⟨cubeModes.m184500,[input9]⟩,⟨cubeModes.m66402,[input10]⟩,⟨cubeModes.m27036,[input11]⟩,⟨cubeModes.m13914,[input12]⟩,⟨cubeModes.m9540,[input13]⟩,⟨cubeModes.m8082,[input14]⟩,⟨cubeModes.m197136,[input15]⟩,⟨cubeModes.m79038,[input16]⟩,⟨cubeModes.m39672,[input17]⟩,⟨cubeModes.m184014,[input18]⟩,⟨cubeModes.m26550,[input19]⟩,⟨cubeModes.m7596,[input20]⟩,⟨cubeModes.m354438,[input21]⟩,⟨cubeModes.m196974,[input22]⟩,⟨cubeModes.m178020,[input23]⟩,⟨cubeModes.m295506,[input24]⟩,⟨cubeModes.m61497,[input25]⟩,⟨cubeModes.m238644,[input26]⟩,⟨cubeModes.m120546,[input27]⟩,⟨cubeModes.m81180,[input28]⟩,⟨cubeModes.m68058,[input29]⟩]

theorem checked : groups.all (fun g => g.check models[7]!) = true := by
  simp [groups,ChunkGroup.check,verified0,verified1,verified2,verified3,verified4,verified5,verified6,verified7,verified8,verified9,verified10,verified11,verified12,verified13,verified14,verified15,verified16,verified17,verified18,verified19,verified20,verified21,verified22,verified23,verified24,verified25,verified26,verified27,verified28,verified29]

theorem span41616 : cubeModes.m41616.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input0 verified0)

theorem span185958 : cubeModes.m185958.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input1 verified1)

theorem span28494 : cubeModes.m28494.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input2 verified2)

theorem span355086 : cubeModes.m355086.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input3 verified3)

theorem span236988 : cubeModes.m236988.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input4 verified4)

theorem span118890 : cubeModes.m118890.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input5 verified5)

theorem span197622 : cubeModes.m197622.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input6 verified6)

theorem span79524 : cubeModes.m79524.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input7 verified7)

theorem span40158 : cubeModes.m40158.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input8 verified8)

theorem span184500 : cubeModes.m184500.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input9 verified9)

theorem span66402 : cubeModes.m66402.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input10 verified10)

theorem span27036 : cubeModes.m27036.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input11 verified11)

theorem span13914 : cubeModes.m13914.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input12 verified12)

theorem span9540 : cubeModes.m9540.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input13 verified13)

theorem span8082 : cubeModes.m8082.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input14 verified14)

theorem span197136 : cubeModes.m197136.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input15 verified15)

theorem span79038 : cubeModes.m79038.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input16 verified16)

theorem span39672 : cubeModes.m39672.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input17 verified17)

theorem span184014 : cubeModes.m184014.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input18 verified18)

theorem span26550 : cubeModes.m26550.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input19 verified19)

theorem span7596 : cubeModes.m7596.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input20 verified20)

theorem span354438 : cubeModes.m354438.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input21 verified21)

theorem span196974 : cubeModes.m196974.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input22 verified22)

theorem span178020 : cubeModes.m178020.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input23 verified23)

theorem span295506 : cubeModes.m295506.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input24 verified24)

theorem span61497 : cubeModes.m61497.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input25 verified25)

theorem span238644 : cubeModes.m238644.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input26 verified26)

theorem span120546 : cubeModes.m120546.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input27 verified27)

theorem span81180 : cubeModes.m81180.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input28 verified28)

theorem span68058 : cubeModes.m68058.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input29 verified29)

end Seven.GateBits.cubeRows11
