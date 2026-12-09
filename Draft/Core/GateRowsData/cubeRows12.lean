module

public import Draft.Core.GateRowsData.Suffix02111
public import Draft.Core.GateRowsData.Suffix021111
public import Draft.Core.GateRowsData.Suffix02112
public import Draft.Core.GateRowsData.Suffix02121
public import Draft.Core.GateRowsData.Suffix02211
public import Draft.Core.GateRowsData.Suffix0222
public import Draft.Core.GateRowsData.cubeModes
public import Draft.Core.GateBlockSpan

@[expose] public section

/-! # Checked boundary blocks for the cube elementary gate -/

namespace Seven.GateBits.cubeRows12

def input0 : Chunk := ⟨0,
      wordBlock 24 24 0x2ac3332ec33335a22535a3824f440b51946e51954159942e6296b162c65472965676278d87289d8728c297281d9a9816a32b0aab4b0bb91a66b91ae6c19ca1c5aca5cccd13cccd54⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified0 : cubeModes.m181782.check models[7]! input0 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix02121.fits (by decide +kernel)

def input1 : Chunk := ⟨0,
      wordBlock 24 23 0x620ea08c19c1111712ac3842ec23335a22535a3824f440b4f454451954159942e6296b162c65476268d8728c297281d9a98169a98c1a32b0aa34a5cb91a66c19ca1cccd13⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified1 : cubeModes.m63684.check models[7]! input1 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix02121.fits (by decide +kernel)

def input2 : Chunk := ⟨0,
      wordBlock 24 23 0x2ec33335a3824f440b4f454b59942e59946e62965662c65472965676268d76278d97281d97289d9a98169a98c1a32b0aa34b0bb91a66b91ae1c0cd13c19ca1c1ad2acccd54⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified2 : cubeModes.m24318.check models[7]! input2 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix02121.fits (by decide +kernel)

def input3 : Chunk := ⟨0,
      wordBlock 24 23 0x8c19c1111712ac3842ec33335a22535a3824f440b4f454b5195416296b172965676268d76278a8728c29a9816a34a5cab4b0bb91a66b91ae1c1ad2ac5aca5cccd13cccd54⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified3 : cubeModes.m11196.check models[7]! input3 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix02121.fits (by decide +kernel)

def input4 : Chunk := ⟨0,
      wordBlock 24 20 0x868d61053a52ccb1834e42e4d581d59167071e1aa75e881862ca89a3233aac0f1c7515ccf530228c794511d61619a66862acaa2c444a2cd13c3268d⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified4 : cubeModes.m119088.check models[7]! input4 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix02112.fits (by decide +kernel)

def input5 : Chunk := ⟨0,
      wordBlock 24 42 0xa3250aab450bab454bc19881c5a225c5a2a5c5a3a5ccc19cccc613ccc654ccc713cec33305589d10e46e29eae62ec54135e42e4f581d53578a5998c2706a6674681686bd549723849ab233a83d13b8340bcc52252ac794622b0a6298817291717621aa872acaa11ca1a34444ab419cb910f1c0c654c1a302c5a0eaccc15c⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified5 : cubeModes.m62226.check models[7]! input5 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix021111.fits (by decide +kernel)

def input6 : Chunk := ⟨0,
      wordBlock 24 24 0xab419cc1a302c5a0eaccc15c2ac6f12d5b5c35e4814f590251edaa5a36f162c902706b6176202e875b5c94edaa9a92709ab244a83d94b9103306248d11126662c913a3248dc19266⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified6 : cubeModes.m236700.check models[7]! input6 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix02211.fits (by decide +kernel)

def input7 : Chunk := ⟨0,
      wordBlock 24 13 0xba90f1c19266cf415c04548d28e6d6515da5863b4bbab0332ccb5c5916f161a902962daaa29481⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified7 : cubeModes.m118602.check models[7]! input7 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix0222.fits (by decide +kernel)

def input8 : Chunk := ⟨0,
      wordBlock 24 24 0x35e4814f49184f5902519daa51edaa5a36f162991362c902706b6176202e872b5c875b5c94edaa9ab244a32481a3448db91033c19244c1a266c456caccc01d06248d08c913111266⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified8 : cubeModes.m79236.check models[7]! input8 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix02211.fits (by decide +kernel)

def input9 : Chunk := ⟨0,
      wordBlock 24 25 0x35a48135a4a84f490251edaa5a36f1629913706b6176202e872b5c875b5c94edaa9a92449a9270a34481a3448da83d94b91033c1a244c1a266c456caccc01d06248d08c91311126662c913⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified9 : cubeModes.m66114.check models[7]! input9 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix02211.fits (by decide +kernel)

def input10 : Chunk := ⟨0,
      wordBlock 24 22 0xc0c654c5a0ea35e4814f491851edaa5a36f162c902706b6176202e875b5c94edaa9a92709ab244a83d94c456caccc01d06248d08c91311126662c913a3248dc19266⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified10 : cubeModes.m61740.check models[7]! input10 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix02211.fits (by decide +kernel)

def input11 : Chunk := ⟨0,
      wordBlock 24 39 0x8ccd54a1ad2ab11171b91c26c116b1c2c654ccc61305589d06354b0a333310e46e1153a529eae12ec54135e42e4f581d5998c2706a6674681686bd549723849ab233a83d13b8340bcc52252ac794622b0a6298817291717621aa872acaa11ca1a34444ab419cb910f1c0c654c1a302c5a0eaccc15c⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified11 : cubeModes.m236538.check models[7]! input11 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix021111.fits (by decide +kernel)

def input12 : Chunk := ⟨0,
      wordBlock 24 39 0x9a9c56af4544af454bc192a1ccc333ccc754d5a3a505589d06354b0a333310e46e29eae12ec54135e42e53578a53578d5998c2706a6672917374681686bd54972384b8340bc4568dcc52252ac794519d61622b0a6298817621aa872acaa11ca1a34444ab419cb910f1c0c654c1a302c5a0eaccc15c⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified12 : cubeModes.m179676.check models[7]! input12 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix021111.fits (by decide +kernel)

def input13 : Chunk := ⟨0,
      wordBlock 24 40 0x991a66a1ad2aa32d2aab4d13b9942ec19881c2c654c5a2a5c6268dccc333cec33305589d06354b08e8d610e46e29eae129eae62ec5414f581d53578a5998c2706a6674681686bd54972384ab419db8340bc4568d519d616298817291717621aaa11ca1a34444ab419cb910f1c0c654c1a302c5a0eaccc15c⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified13 : cubeModes.m61578.check models[7]! input13 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix021111.fits (by decide +kernel)

def input14 : Chunk := ⟨0,
      wordBlock 24 41 0xb9142ec19a66ccc23306354b08e8d61153a529eae12ab7942ec54135a42e51ed6153578a53578d5998c262c881706a6672917374681686bd5386bd54875aca972384a32444a83d13ab419db8340bc5a0eecc52252ac7942ec5445998c1622b0a7291717621aa872acaa11ca1ab419cb910f1c0c654c1a302ccc15c⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified14 : cubeModes.m22212.check models[7]! input14 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix021111.fits (by decide +kernel)

def input15 : Chunk := ⟨0,
      wordBlock 24 41 0xb9142ec196b1c19881c4a0eaccc333ccc8130a333310e46e1153a529eae12ab7942ec54135e42e51ed6153578a53578d5998c272917374681686bd5386bd54875aca972384a32444a83d13b8340bc4568dc5a0eecc52252ac794519d61622b0a6298817621aa872acaa11ca1ab419cb910f1c0c654c1a302ccc15c⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified15 : cubeModes.m9090.check models[7]! input15 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix021111.fits (by decide +kernel)

def input16 : Chunk := ⟨0,
      wordBlock 24 38 0xab4d13b91ca1c2c654ccc713cec33306354b08e8d60a333310e46e1153a529eae12ec54135e42e53578a5998c2706a6674681686bd54972384a83d13b8340bc4568dcc52252ac794519d61622b0a6298817291717621aa872acaa11ca1a34444ab419cb910f1c0c654c1a302c5a0eaccc15c⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified16 : cubeModes.m60120.check models[7]! input16 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix021111.fits (by decide +kernel)

def input17 : Chunk := ⟨0,
      wordBlock 24 27 0x624a808c9181112702ac6f12d5b5c35e4814f49184f590251edaa5a36f162c902706b6176202e875b5c94edaa9ab244a32481a83d94c19244c456caccc01d06248d08c91311126662c913a3248dc19266⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified17 : cubeModes.m59634.check models[7]! input17 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix02121.fits (by decide +kernel)

def input18 : Chunk := ⟨0,
      wordBlock 24 27 0x706a667468169ab233a83d13c4568d2ac794519d615998c16298817621aa872aca972382a11ca1ab419cb910f1c1a302c5a0eaccc15c622a667291aa746881a11d13ab40f1b83444c0c68dc5a15ccc5302⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified18 : cubeModes.m177570.check models[7]! input18 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix02211.fits (by decide +kernel)

def input19 : Chunk := ⟨0,
      wordBlock 24 25 0x25a54425aae626b54426b6b149e8c149ed2a4b478a4b478d4b48c16c5b0a929382929384929d53929d54935382935384935a5cb7219cd83654d990ea6ec1736ec813b7219db7240dd99226⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified19 : cubeModes.m413388.check models[7]! input19 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix02112.fits (by decide +kernel)

def input20 : Chunk := ⟨0,
      wordBlock 24 19 0x35e42e5998c286bd549ab233a83d13ab419db8340bc4568dcc52252ac794519d615998c1629881729171872acaa34444ab419cc1a302ccc15c⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified20 : cubeModes.m179379.check models[7]! input20 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix02111.fits (by decide +kernel)

def input21 : Chunk := ⟨0,
      wordBlock 24 22 0x2233002246e25aae626b54126b54426b6b149ed2a4b478d4b48c26c5b0a929d53929d54935382935384935a5cb46ca1b7219c6ec1736ec813b7219dd990eed99226⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified21 : cubeModes.m356526.check models[7]! input21 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix02112.fits (by decide +kernel)

def input22 : Chunk := ⟨0,
      wordBlock 24 42 0x8ac3849a9ac1a32d0ac1946ec196a1c5a8c2ccc813cec333d5a3a505589d08e8d60a333310e46e1153a529eae135e42e4f581d53578a53578d5998c2706a6674681686bd549ab233ab419db8340bc5a0ee2ac7942ec544519d61622b0a6298817291717621aa872aca972382a11ca1a34444ab419cc1a302c5a0eaccc15c⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified22 : cubeModes.m238428.check models[7]! input22 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix021111.fits (by decide +kernel)

def input23 : Chunk := ⟨0,
      wordBlock 24 45 0x974384b91226bb240dbb440bccc813cd9226cda225d5a1aa05589d06354b08e8d60a333310e46e1153a529eae129eae62ec54135a42e4f481d51ed6153578a53578d5998c262c88172917374681686bd53875aca9723849a9233a32444ab419db8340bc5a0eecc52256298817291717621aaa34444ab419cb910f1c0c654c1a302c5a0eaccc15c⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified23 : cubeModes.m199062.check models[7]! input23 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix021111.fits (by decide +kernel)

def input24 : Chunk := ⟨0,
      wordBlock 24 41 0x8ec333a32c9db91466c1966ec5a8c2ccc81306354b08e8d60a333310e46e1153a529eae129eae62ab7942ec54135e42e4f581d51ed6153578a5998c2706a6672917374681686bd549723849ab233a32444ab419dc19302c4568dc5a0ee2ac7946298817291717621aa872acaa34444b910f1c1a302c5a0eaccc15c⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified24 : cubeModes.m185940.check models[7]! input24 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix021111.fits (by decide +kernel)

def input25 : Chunk := ⟨0,
      wordBlock 24 29 0x2ac3332ac3842ec33335a38235a3a54f45444f454b51946e51954159946e62268d6296b172965676278a76278d87289d8728c297289d9a98c19a98d6a32b0aa34a5cab4b0bb91ae1b91ae6c0cd13c19ca1cccd53cccd54⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified25 : cubeModes.m181566.check models[7]! input25 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix02121.fits (by decide +kernel)

def input26 : Chunk := ⟨0,
      wordBlock 24 22 0x8c19c1111712ac3842ec33335a3a54f454b51954159946e6296b172965676278a8728c297289d9a98c19a98d6a34a5cab4b0bb91ae1b91ae6c1ad2ac5aca5cccd53⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified26 : cubeModes.m63468.check models[7]! input26 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix02121.fits (by decide +kernel)

def input27 : Chunk := ⟨0,
      wordBlock 24 22 0xb83ae1cc5d54cccd2808c19c1111712ac3842ec33335a38235a3a54f45444f454b59946e62268d6296566296b17296568728c29a98c19a98d6a11a66a32b0ac0cd13⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified27 : cubeModes.m24102.check models[7]! input27 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix02121.fits (by decide +kernel)

def input28 : Chunk := ⟨0,
      wordBlock 24 24 0x9a98c2b83ae1cc5d54cccd280620ea08c19c1111712ac38435a3a54f454b51954159946e6296b162c65476278a76278d8728c297289d9a98d6a32b0aa34a5cb91ae6c1ad2acccd54⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified28 : cubeModes.m10980.check models[7]! input28 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix02121.fits (by decide +kernel)

def input29 : Chunk := ⟨0,
      wordBlock 24 38 0x9a9ac1b91466c5a3a5ccc654ccc794cec333d5a38206354b0a333310e46e1153a529eae12ec54135e42e4f581d53578a53578d5998c274681686bd549723849ab233a83d13b8340bc4568d2ac794519d61622b0a6298817291717621aa872acaa11ca1a34444ab419cb910f1c1a302ccc15c⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified29 : cubeModes.m236970.check models[7]! input29 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix021111.fits (by decide +kernel)

def groups : List ChunkGroup := [⟨cubeModes.m181782,[input0]⟩,⟨cubeModes.m63684,[input1]⟩,⟨cubeModes.m24318,[input2]⟩,⟨cubeModes.m11196,[input3]⟩,⟨cubeModes.m119088,[input4]⟩,⟨cubeModes.m62226,[input5]⟩,⟨cubeModes.m236700,[input6]⟩,⟨cubeModes.m118602,[input7]⟩,⟨cubeModes.m79236,[input8]⟩,⟨cubeModes.m66114,[input9]⟩,⟨cubeModes.m61740,[input10]⟩,⟨cubeModes.m236538,[input11]⟩,⟨cubeModes.m179676,[input12]⟩,⟨cubeModes.m61578,[input13]⟩,⟨cubeModes.m22212,[input14]⟩,⟨cubeModes.m9090,[input15]⟩,⟨cubeModes.m60120,[input16]⟩,⟨cubeModes.m59634,[input17]⟩,⟨cubeModes.m177570,[input18]⟩,⟨cubeModes.m413388,[input19]⟩,⟨cubeModes.m179379,[input20]⟩,⟨cubeModes.m356526,[input21]⟩,⟨cubeModes.m238428,[input22]⟩,⟨cubeModes.m199062,[input23]⟩,⟨cubeModes.m185940,[input24]⟩,⟨cubeModes.m181566,[input25]⟩,⟨cubeModes.m63468,[input26]⟩,⟨cubeModes.m24102,[input27]⟩,⟨cubeModes.m10980,[input28]⟩,⟨cubeModes.m236970,[input29]⟩]

theorem checked : groups.all (fun g => g.check models[7]!) = true := by
  simp [groups,ChunkGroup.check,verified0,verified1,verified2,verified3,verified4,verified5,verified6,verified7,verified8,verified9,verified10,verified11,verified12,verified13,verified14,verified15,verified16,verified17,verified18,verified19,verified20,verified21,verified22,verified23,verified24,verified25,verified26,verified27,verified28,verified29]

theorem span181782 : cubeModes.m181782.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input0 verified0)

theorem span63684 : cubeModes.m63684.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input1 verified1)

theorem span24318 : cubeModes.m24318.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input2 verified2)

theorem span11196 : cubeModes.m11196.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input3 verified3)

theorem span119088 : cubeModes.m119088.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input4 verified4)

theorem span62226 : cubeModes.m62226.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input5 verified5)

theorem span236700 : cubeModes.m236700.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input6 verified6)

theorem span118602 : cubeModes.m118602.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input7 verified7)

theorem span79236 : cubeModes.m79236.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input8 verified8)

theorem span66114 : cubeModes.m66114.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input9 verified9)

theorem span61740 : cubeModes.m61740.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input10 verified10)

theorem span236538 : cubeModes.m236538.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input11 verified11)

theorem span179676 : cubeModes.m179676.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input12 verified12)

theorem span61578 : cubeModes.m61578.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input13 verified13)

theorem span22212 : cubeModes.m22212.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input14 verified14)

theorem span9090 : cubeModes.m9090.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input15 verified15)

theorem span60120 : cubeModes.m60120.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input16 verified16)

theorem span59634 : cubeModes.m59634.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input17 verified17)

theorem span177570 : cubeModes.m177570.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input18 verified18)

theorem span413388 : cubeModes.m413388.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input19 verified19)

theorem span179379 : cubeModes.m179379.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input20 verified20)

theorem span356526 : cubeModes.m356526.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input21 verified21)

theorem span238428 : cubeModes.m238428.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input22 verified22)

theorem span199062 : cubeModes.m199062.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input23 verified23)

theorem span185940 : cubeModes.m185940.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input24 verified24)

theorem span181566 : cubeModes.m181566.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input25 verified25)

theorem span63468 : cubeModes.m63468.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input26 verified26)

theorem span24102 : cubeModes.m24102.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input27 verified27)

theorem span10980 : cubeModes.m10980.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input28 verified28)

theorem span236970 : cubeModes.m236970.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input29 verified29)

end Seven.GateBits.cubeRows12
