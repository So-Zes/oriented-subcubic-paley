module

public import Draft.Core.GateRowsData.Suffix01221
public import Draft.Core.GateRowsData.Suffix021111
public import Draft.Core.GateRowsData.Suffix02112
public import Draft.Core.GateRowsData.Suffix02121
public import Draft.Core.GateRowsData.Suffix02211
public import Draft.Core.GateRowsData.Suffix0222
public import Draft.Core.GateRowsData.cubeModes
public import Draft.Core.GateBlockSpan

@[expose] public section

/-! # Checked boundary blocks for the cube elementary gate -/

namespace Seven.GateBits.cubeRows13

def input0 : Chunk := ⟨0,
      wordBlock 24 39 0xc5a302ccc313ccc813d5a3a505589d06354b08e8d60a333310e46e1153a529eae12ec54135e42e4f581d53578a5998c2706a6674681686bd5386bd549ab233ab419db8340bc4568dc5a0ee2ac794519d616298817291717621aa872aca972382a34444ab419cb910f1c0c654c1a302c5a0eaccc15c⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified0 : cubeModes.m180108.check models[7]! input0 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix021111.fits (by decide +kernel)

def input1 : Chunk := ⟨0,
      wordBlock 24 38 0xc5a225c5a8c2ccc794cec33305589d06354b08e8d60a333310e46e1153a529eae129eae62ec54135e42e4f581d53578a53578d5998c274681686bd549723849ab233b8340bc4568d2ac794519d61622b0a6298817291717621aa872acaa11ca1a34444ab419cb910f1c0c654c5a0eaccc15c⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified1 : cubeModes.m62010.check models[7]! input1 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix021111.fits (by decide +kernel)

def input2 : Chunk := ⟨0,
      wordBlock 24 43 0x29eae129eae62ec54135a42e4f481d4f581d51ed6153578a53578d5998c262c881706a6674681686bd5386bd54875aca9723849a92339ab233a32444a83d13b8340bc19302c4568dc5a0eecc52252ac7942ec544519d615998c1622b0a6298817291717621aa872aca972382a11ca1a34444ab419cb910f1c0c654c5a0eaccc15c⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified2 : cubeModes.m22644.check models[7]! input2 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix021111.fits (by decide +kernel)

def input3 : Chunk := ⟨0,
      wordBlock 24 38 0xc5a8c2ccc794ccc81329eae12ab7942ec54135a42e4f581d51ed6153578a5998c262c881706a6672917374681686bd54875aca9723849a9233a32444a83d13b8340bc19302c4568dc5a0eecc5225622b0a6298817291717621aaa11ca1a34444ab419cb910f1c0c654c1a302c5a0eaccc15c⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified3 : cubeModes.m9522.check models[7]! input3 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix021111.fits (by decide +kernel)

def input4 : Chunk := ⟨0,
      wordBlock 24 26 0xcc52252ec5445998c17621aa872acaa11ca1ab419cc0c654c5a0eaccc15c06246e08c89d1113332ac6b035e5414f48c1706b0a762171872a589a9382a83ca1b9119cc45654ccc0eaa3440bc1a225⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified4 : cubeModes.m60552.check models[7]! input4 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix02121.fits (by decide +kernel)

def input5 : Chunk := ⟨0,
      wordBlock 24 25 0x2233002246e25aae126b54126b54426b6b149ed2a4b478a4b478d4b48c26c5b0a929d53935382935384935a5cb46ca1b7219cd83654d990ea6ec1736ec813b7219db7240dd990eed99226⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified5 : cubeModes.m354582.check models[7]! input5 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix02112.fits (by decide +kernel)

def input6 : Chunk := ⟨0,
      wordBlock 24 48 0x9a92169a92c19a9ac1a32c9daf415caf454bb11d61b91c26b91ce6b9946ec192a1c19666c19681c2268dc296b1c8c19cccc613cec333d5a1aad5a22505589d06354b08e8d60a333310e46e1153a529eae12ec5414f581d53578a5998c2706a6686bd5386bd54a83d132ac794519d61622b0a6298817291717621aaa11ca1a34444ab419cb910f1c1a302c5a0eaccc15c⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified6 : cubeModes.m236484.check models[7]! input6 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix021111.fits (by decide +kernel)

def input7 : Chunk := ⟨0,
      wordBlock 24 22 0xab419cccc15c04354b0868d61053a52ccb1834e42e4d581d5916709a323328c794511d61619881719a6675a1aa862acaa2c444aacd13ba90f1c32302c7268dcf415c⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified7 : cubeModes.m118386.check models[7]! input7 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix02112.fits (by decide +kernel)

def input8 : Chunk := ⟨0,
      wordBlock 24 39 0x62ca448ecd139b4a5ca32d02c19681c1a12ac4c15cccc713d5a22506354b0a33331153a529eae12ab7942ec54135a42e35e42e53578a5998c262c881706a6674681686bd549723849a9233a32444a83d13c19302c4568d519d615998c17291717621aa872aca972382ab419cb910f1c5a0eaccc15c⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified8 : cubeModes.m197118.check models[7]! input8 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix021111.fits (by decide +kernel)

def input9 : Chunk := ⟨0,
      wordBlock 24 40 0x9a9c56ab450bbb240dc19666c296b1c5a2a5ccc754cec33306354b08e8d610e46e1153a52ec54135a42e35e42e4f481d4f581d53578a5998c274681686bd549a9233a32444a83d13b8340bc4568dc5a0ee622b0a6298817291717621aa972382a11ca1a34444ab419cb910f1c0c654c1a302c5a0eaccc15c⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified9 : cubeModes.m79020.check models[7]! input9 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix021111.fits (by decide +kernel)

def input10 : Chunk := ⟨0,
      wordBlock 24 42 0x599c6e8b4b0b8f4b0b9a9af1b11171c1a2a5ccc71308e8d60a333329eae12ab79435e42e4f481d4f581d53578a5998c262c88174681686bd549723849ab233a32444ab419dc4568dcc52252ac7942ec544519d61622b0a6298817291717621aa872aca972382a11ca1a34444ab419cb910f1c0c654c1a302c5a0eaccc15c⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified10 : cubeModes.m183996.check models[7]! input10 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix021111.fits (by decide +kernel)

def input11 : Chunk := ⟨0,
      wordBlock 24 39 0xab450bc04654c192a1c19681c296b1c5a2a5c6268d06354b10e46e1153a529eae12ab79435a42e4f481d51ed6153578a5998c262c881706a6674681686bd539723849a9233a32444b8340bc19302cc52252ec544622b0a6298817621aa872acaa11ca1a34444ab419cb910f1c1a302c5a0eaccc15c⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified11 : cubeModes.m65898.check models[7]! input11 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix021111.fits (by decide +kernel)

def input12 : Chunk := ⟨0,
      wordBlock 24 42 0x9a9af19a9c56a3268da32c9dab4584af4544b91ce6c0ca5cc1966ec19a66c5a2c2ccc713ccc754ccc813d5a1aa05589d06354b08e8d60a333310e46e1153a529eae129eae62ec54135e42e4f581d53578a5998c2706a6686bd54972384ab419db8340b519d61622b0a629881729171872acaa34444b910f1c1a302ccc15c⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified12 : cubeModes.m179622.check models[7]! input12 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix021111.fits (by decide +kernel)

def input13 : Chunk := ⟨0,
      wordBlock 24 42 0x9a90f1ab4384ab450bb91226b990eec0ca5cc1966ec296b1c5a2a5c5a8c2c6268dcec17305589d08e8d60a33331153a529eae12ec54135e42e4f581d53578a5998c2706a6674681686bd549723849ab233a83d132ac794519d61622b0a6298817291717621aa872acaa11ca1a34444b910f1c0c654c1a302c5a0eaccc15c⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified13 : cubeModes.m61524.check models[7]! input13 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix021111.fits (by decide +kernel)

def input14 : Chunk := ⟨0,
      wordBlock 24 45 0xb91ce6c19a66ccc81305589d06354b08e8d60a333310e46e1153a529eae129eae62ec54135a42e4f481d4f581d51ed6153578a5998c262c881706a6672917374681686bd5386bd549723849a9233a32444b8340bc19302c4568dc5a0eecc52252ac794519d61622b0a7291717621aa872acaa11ca1a34444ab419cb910f1c0c654c1a302ccc15c⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified14 : cubeModes.m22158.check models[7]! input14 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix021111.fits (by decide +kernel)

def input15 : Chunk := ⟨0,
      wordBlock 24 44 0xb91ce6c19a66ccc81305589d08e8d610e46e1153a529eae12ab7942ec54135a42e35e42e4f481d4f581d53578a5998c262c881706a6674681686bd5386bd54875aca9723849a92339ab233a32444a83d13b8340bc19302c4568dcc52252ac794519d61622b0a6298817291717621aa872acaa34444ab419cb910f1c1a302c5a0eaccc15c⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified15 : cubeModes.m9036.check models[7]! input15 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix021111.fits (by decide +kernel)

def input16 : Chunk := ⟨0,
      wordBlock 24 39 0x9a9c56ab454bb91171c19666c296b1c5a3a5ccc19cccc613ccc794cec33305589d06354b08e8d60a333310e46e1153a529eae135e42e4f581d53578a5998c2706a66746816972384a83d13b8340bcc52252ec544519d61622b0a7291717621aaa11ca1a34444b910f1c0c654c1a302c5a0eaccc15c⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified16 : cubeModes.m60066.check models[7]! input16 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix021111.fits (by decide +kernel)

def input17 : Chunk := ⟨0,
      wordBlock 24 25 0xc0c654c1a302ccc15c2ac6f135a4a835e4814f49184f590251edaa5a36f162c902706b6176202e875b5c9a92709ab244a34481a83d94b91033c1a244c456caccc01d62c913a3248dc19266⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified17 : cubeModes.m59580.check models[7]! input17 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix02121.fits (by decide +kernel)

def input18 : Chunk := ⟨0,
      wordBlock 24 25 0x2233002246e25a54425aae125aae626b54126b6b149e8c149e8c24b478a4b478d4b48c2929384929d53929d54935382b46ca1b7219cd836546ec1736ec813b7219db7240dd990eed99226⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified18 : cubeModes.m354420.check models[7]! input18 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix02112.fits (by decide +kernel)

def input19 : Chunk := ⟨0,
      wordBlock 24 42 0xa32c9daf454bb91226b9146ec5a8c2ccc813d5a3a505589d06354b0a333310e46e1153a529eae129eae62ec54135e42e53578a706a6672917374681686bd5386bd549ab233b8340bcc52252ac7942ec544519d615998c1622b0a6298817291717621aa872aca972382a11ca1a34444ab419cb910f1c0c654c5a0eaccc15c⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified19 : cubeModes.m179460.check models[7]! input19 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix021111.fits (by decide +kernel)

def input20 : Chunk := ⟨0,
      wordBlock 24 41 0xab4d13b91d61c5a302c5a6a5ccc233ccc31305589d06354b08e8d60a333310e46e1153a529eae12ec54135e42e4f581d53578a5998c2706a6672917374681686bd549723849ab233c4568dcc52252ac794519d61622b0a6298817291717621aa872acaa11ca1a34444ab419cb910f1c0c654c1a302c5a0eaccc15c⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified20 : cubeModes.m178002.check models[7]! input20 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix021111.fits (by decide +kernel)

def input21 : Chunk := ⟨0,
      wordBlock 24 40 0xa3445caf454bb11171c1a32ac5a2a5c8c19cccc333d5a38205589d06354b08e8d60a333310e46e1153a529eae135e42e4f581d53578a74681686bd549ab233a83d13c4568dc5a0eecc52252ac7942ec544519d615998c1622b0a7291717621aa872aca972382a11ca1ab419cb910f1c0c654c5a0eaccc15c⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified21 : cubeModes.m177516.check models[7]! input21 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix021111.fits (by decide +kernel)

def input22 : Chunk := ⟨0,
      wordBlock 24 15 0xb7240dd990eed9922649e8e14b479d6c58256ec141929d73b46416b72184d8320b00c45402230a25aaea929d71⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified22 : cubeModes.m354366.check models[7]! input22 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix0222.fits (by decide +kernel)

def input23 : Chunk := ⟨0,
      wordBlock 24 25 0x5589d0a333310e46ec5a0eaccc15c0558a50a330b10e45629eaee53579c7468267468a186bd71a11d33b83413c0c69dcc530a2ec5545998e1622b2a72914197238da11cb1ab4184c5a0c2⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified23 : cubeModes.m236268.check models[7]! input23 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix02211.fits (by decide +kernel)

def input24 : Chunk := ⟨0,
      wordBlock 24 27 0x29eaee29eb2a53579c53579d622b287468267468a186bd7186bd73a11d33b83413b83454c0c69dcc520dcc530a2ec5532ec5545998e15998e6622b2a72914197238a97238da11cb1ab4184c0c65cc5a0c2⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified24 : cubeModes.m196902.check models[7]! input24 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix02211.fits (by decide +kernel)

def input25 : Chunk := ⟨0,
      wordBlock 24 27 0x29eaee29eb2a53579c53579d622b287468267468a186bd7186bd73a11d33b83413b83454c0c69dcc520dcc530a2ec5532ec5545998e15998e6622b2a72914197238a97238da11cb1ab4184c0c65cc5a0c2⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified25 : cubeModes.m183780.check models[7]! input25 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix02211.fits (by decide +kernel)

def input26 : Chunk := ⟨0,
      wordBlock 24 27 0x29eaee29eb2a53579c53579d622b287468267468a186bd7186bd73a11d33b83413b83454c0c69dcc520dcc530a2ec5532ec5545998e15998e6622b2a72914197238a97238da11cb1ab4184c0c65cc5a0c2⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified26 : cubeModes.m179406.check models[7]! input26 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix02211.fits (by decide +kernel)

def input27 : Chunk := ⟨0,
      wordBlock 24 25 0x53579c53579d7291847468267468a186bcb186bd73a11d33ab40c1b83413b83454c5a144cc520dcc530a2ec4132ec5532ec5545998e15998e6622b2a72914197220da11cb1c0c65cc5a0c2⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified27 : cubeModes.m177948.check models[7]! input27 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix02211.fits (by decide +kernel)

def input28 : Chunk := ⟨0,
      wordBlock 24 23 0x53565c53579d7468267468a186bd7186bd73b83413b83454c0c658cc520dcc530a2ec4132ec5545998265998e15998e6622b2a72914197238a97238da11cb1ab4184c5a0c2⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified28 : cubeModes.m177462.check models[7]! input28 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix02211.fits (by decide +kernel)

def input29 : Chunk := ⟨0,
      wordBlock 24 19 0x9888d6a86b0ab91ae6c09656c5b0eecccd5329b3022ed3333523a54e454b53644459b46e72d65474078d86d88197689d9898d6c5bca1cc0d53⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified29 : cubeModes.m37182.check models[7]! input29 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix01221.fits (by decide +kernel)

def groups : List ChunkGroup := [⟨cubeModes.m180108,[input0]⟩,⟨cubeModes.m62010,[input1]⟩,⟨cubeModes.m22644,[input2]⟩,⟨cubeModes.m9522,[input3]⟩,⟨cubeModes.m60552,[input4]⟩,⟨cubeModes.m354582,[input5]⟩,⟨cubeModes.m236484,[input6]⟩,⟨cubeModes.m118386,[input7]⟩,⟨cubeModes.m197118,[input8]⟩,⟨cubeModes.m79020,[input9]⟩,⟨cubeModes.m183996,[input10]⟩,⟨cubeModes.m65898,[input11]⟩,⟨cubeModes.m179622,[input12]⟩,⟨cubeModes.m61524,[input13]⟩,⟨cubeModes.m22158,[input14]⟩,⟨cubeModes.m9036,[input15]⟩,⟨cubeModes.m60066,[input16]⟩,⟨cubeModes.m59580,[input17]⟩,⟨cubeModes.m354420,[input18]⟩,⟨cubeModes.m179460,[input19]⟩,⟨cubeModes.m178002,[input20]⟩,⟨cubeModes.m177516,[input21]⟩,⟨cubeModes.m354366,[input22]⟩,⟨cubeModes.m236268,[input23]⟩,⟨cubeModes.m196902,[input24]⟩,⟨cubeModes.m183780,[input25]⟩,⟨cubeModes.m179406,[input26]⟩,⟨cubeModes.m177948,[input27]⟩,⟨cubeModes.m177462,[input28]⟩,⟨cubeModes.m37182,[input29]⟩]

theorem checked : groups.all (fun g => g.check models[7]!) = true := by
  simp [groups,ChunkGroup.check,verified0,verified1,verified2,verified3,verified4,verified5,verified6,verified7,verified8,verified9,verified10,verified11,verified12,verified13,verified14,verified15,verified16,verified17,verified18,verified19,verified20,verified21,verified22,verified23,verified24,verified25,verified26,verified27,verified28,verified29]

theorem span180108 : cubeModes.m180108.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input0 verified0)

theorem span62010 : cubeModes.m62010.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input1 verified1)

theorem span22644 : cubeModes.m22644.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input2 verified2)

theorem span9522 : cubeModes.m9522.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input3 verified3)

theorem span60552 : cubeModes.m60552.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input4 verified4)

theorem span354582 : cubeModes.m354582.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input5 verified5)

theorem span236484 : cubeModes.m236484.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input6 verified6)

theorem span118386 : cubeModes.m118386.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input7 verified7)

theorem span197118 : cubeModes.m197118.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input8 verified8)

theorem span79020 : cubeModes.m79020.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input9 verified9)

theorem span183996 : cubeModes.m183996.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input10 verified10)

theorem span65898 : cubeModes.m65898.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input11 verified11)

theorem span179622 : cubeModes.m179622.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input12 verified12)

theorem span61524 : cubeModes.m61524.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input13 verified13)

theorem span22158 : cubeModes.m22158.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input14 verified14)

theorem span9036 : cubeModes.m9036.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input15 verified15)

theorem span60066 : cubeModes.m60066.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input16 verified16)

theorem span59580 : cubeModes.m59580.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input17 verified17)

theorem span354420 : cubeModes.m354420.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input18 verified18)

theorem span179460 : cubeModes.m179460.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input19 verified19)

theorem span178002 : cubeModes.m178002.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input20 verified20)

theorem span177516 : cubeModes.m177516.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input21 verified21)

theorem span354366 : cubeModes.m354366.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input22 verified22)

theorem span236268 : cubeModes.m236268.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input23 verified23)

theorem span196902 : cubeModes.m196902.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input24 verified24)

theorem span183780 : cubeModes.m183780.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input25 verified25)

theorem span179406 : cubeModes.m179406.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input26 verified26)

theorem span177948 : cubeModes.m177948.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input27 verified27)

theorem span177462 : cubeModes.m177462.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input28 verified28)

theorem span37182 : cubeModes.m37182.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input29 verified29)

end Seven.GateBits.cubeRows13
