module

public import Draft.Core.GateRowsData.Suffix021111
public import Draft.Core.GateRowsData.Suffix02112
public import Draft.Core.GateRowsData.Suffix02121
public import Draft.Core.GateRowsData.Suffix02211
public import Draft.Core.GateRowsData.doubleK4RevModes
public import Draft.Core.GateBlockSpan

@[expose] public section

/-! # Checked boundary blocks for the doubleK4Rev elementary gate -/

namespace Seven.GateBits.doubleK4RevRows7

def input0 : Chunk := ⟨0,
      wordBlock 24 40 0xc5a1a5c5c1adcc22f6053d640a6ac9298ba42e8c642e8d122ec4c92ee4c93507493547494e0cd24e1cd253071253074953571259999259d992621cd2626ac972e4c97419927423a4868c64868d1286bc64970712970749973364988ba498aba4a13d64a14749ab3364b81992b84549c0aba4c5d992cc4549⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified0 : doubleK4RevModes.m65720.check models[12]! input0 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix021111.fits (by decide +kernel)

def input1 : Chunk := ⟨0,
      wordBlock 24 38 0xb845adc5c1adcc52f6053d640a6ac910d792298a892e8c642ee4c93507493547494e0cd24e1cd2530712530749598a8959999259d992621cd2626ac972e4c97419927423a4868c64868d1286bc6497071297074997236497336498aba4a13d64a14749ab3364c0aba4c0d792c5d992cc4549⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified1 : doubleK4RevModes.m26354.check models[12]! input1 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix021111.fits (by decide +kernel)

def input2 : Chunk := ⟨0,
      wordBlock 24 26 0x626ac9741992972364a13d64ab3364b81992b84549c0aba4c0d792c5d992cc4549056d5c10b7aa2eecca35494b4e12d672a46072a4f197376198a5a5ab1310ab135cb8494bc0db942981958680ce⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified2 : doubleK4RevModes.m13232.check models[12]! input2 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix02112.fits (by decide +kernel)

def input3 : Chunk := ⟨0,
      wordBlock 24 37 0xa14676b835adc0ab1bc0c636c5a1a5c5c1adcc52f6053d640a6ac910d792298a89298ba42e8d122ec4c92ee4c93547494e0cd253071253074953571259999259d992621cd2626ac972e4c97419927423a4868c64868d1286bc64970749973364988ba498aba4a13d64ab3364cc4549⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified3 : doubleK4RevModes.m6914.check models[12]! input3 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix021111.fits (by decide +kernel)

def input4 : Chunk := ⟨0,
      wordBlock 24 35 0xab40adb845adc0c636c5c1adcc52f6cc5394053d640a6ac910d792298ba429ea892e8c642e8d122ec4c93507494e1cd2530712530749598a89598ba459d992621cd2626ac97419927423a4868d1286bc64970712970749972364988ba498aba4a13d64b84549cc4549⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified4 : doubleK4RevModes.m2540.check models[12]! input4 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix021111.fits (by decide +kernel)

def input5 : Chunk := ⟨0,
      wordBlock 24 34 0x626a1b72a0f686a11b98b5ada14676ab414bb845adc0ab1bc5c1adcc52f6053d640a6ac910d792298ba429ea892ee4c93547494e1cd2530749535712598a89598ba459d992621cd272e4c97419927423a486bc64970749973364ab3364b81992c0d792cc4549⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified5 : doubleK4RevModes.m1082.check models[12]! input5 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix021111.fits (by decide +kernel)

def input6 : Chunk := ⟨0,
      wordBlock 24 29 0x72a11ba14676ab414bb835adc0ab1bc5c1adcc52f6053d640a6ac910d792298a892e8d122ee4c93547494e1cd2530749535712598ba459d992621cd2626ac97419927423a4868c6497071297074998aba4ab3364cc4549⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified6 : doubleK4RevModes.m6752.check models[12]! input6 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix02121.fits (by decide +kernel)

def input7 : Chunk := ⟨0,
      wordBlock 24 20 0x290b64296b4936c6ce4d8d954d8da44d9d955206ce5256d2602b637264c9848d9584bda49686ce96a2649b2b63a01d95a046cebb4549c046cec4d992⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified7 : doubleK4RevModes.m65666.check models[12]! input7 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix02211.fits (by decide +kernel)

def input8 : Chunk := ⟨0,
      wordBlock 24 22 0x290b64296b492de4893686ce4d8d954d9d955206ce5256d25b0b635b5912606b497264c9769912848d9284bda496b2649b0b499b0b63a01d92a03da4a046cea93364⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified8 : doubleK4RevModes.m2486.check models[12]! input8 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix02211.fits (by decide +kernel)

def input9 : Chunk := ⟨0,
      wordBlock 24 23 0x3686ce4d8d954d9d955256d25b0b645b59127264c976991276a264848d9584bda496871296a2649b0b639b2b639b2b64a01d95a046cea93364bb4549c02b63c4d992cdc489⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified9 : doubleK4RevModes.m6698.check models[12]! input9 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix02211.fits (by decide +kernel)

def input10 : Chunk := ⟨0,
      wordBlock 24 23 0x13d640256d2026ac9258d95268c64498ba44b0a894b0b636c1d956c23a46e64896e9d129286ce930712930749b446ceb53264b71912b74749d82b63d9aa64d9c489d9d992⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified10 : doubleK4RevModes.m20180.check models[12]! input10 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix02121.fits (by decide +kernel)

def input11 : Chunk := ⟨0,
      wordBlock 24 34 0x98b5ada13c2dab40adab414bb845adc0ab1bc0d636c5c1adcc52f6053c64053d640a6a890a6ac910d792298ba429ea892e8d122ee4c93547494e1cd2530689535712598a64621cd2626a897418d2742364868cd286bc6497068997071297336498aba4a13c64⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified11 : doubleK4RevModes.m20018.check models[12]! input11 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix021111.fits (by decide +kernel)

def input12 : Chunk := ⟨0,
      wordBlock 24 28 0x498ba44991954b0a894b0b636c23a46c65496e1cd26e64896e64c96e9cd26ea2649286ce930689930712932163b418d2b446ceb53264b54749b73364b74689d844c9d84549d858d2d8aba4d8d912d9aa64d9c489⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified12 : doubleK4RevModes.m578.check models[12]! input12 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix02112.fits (by decide +kernel)

def input13 : Chunk := ⟨0,
      wordBlock 24 36 0x98b5adb845adc5a1a5cc52f6053d640a6a8910d712298ba429ea892e8d123507494e0cd2530749535712598a64599992621cd2626a897418d27423647423a4868c64868cd286bc64970689972364988ba4a13c64a13d64a14749b818d2b844c9c0aba4c0d712cc23a4cc4549⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified13 : doubleK4RevModes.m59330.check models[12]! input13 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix021111.fits (by decide +kernel)

def input14 : Chunk := ⟨0,
      wordBlock 24 35 0x98b5adab40adc0ab1bc0d636c5c1adcc52f6053c640a6a8910d792298a6429ea892e8d122ee4c93547494e1cd2530689535712598a6459d992621cd2626ac97418d27423a4868d1286bc6497068997336498aba4a13c64a14749ab3364b818d2b84549cc23a4cc44c9⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified14 : doubleK4RevModes.m19964.check models[12]! input14 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix021111.fits (by decide +kernel)

def input15 : Chunk := ⟨0,
      wordBlock 24 36 0x626a1b98b5ada11d5ca14636a14676ab115bb835adc0ab1bc0c7aac0d636c5c1adcc52f6053d640a6a8910d792298a6429ea892ee4c93547494e0cd2530689598a64598a8959d992621cd272e4c97418d27423a4868c64868d1297336498aba4a13d64b818d2b84549cc4549⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified15 : doubleK4RevModes.m6842.check models[12]! input15 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix021111.fits (by decide +kernel)

def input16 : Chunk := ⟨0,
      wordBlock 24 28 0x498ba44991954b0a894b0b636c23a46c65496e1cd26e64896e64c96e9cd26ea2649286ce930689930712932163b418d2b446ceb53264b54749b73364b74689d844c9d84549d858d2d8aba4d8d912d9aa64d9c489⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified16 : doubleK4RevModes.m524.check models[12]! input16 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix02112.fits (by decide +kernel)

def input17 : Chunk := ⟨0,
      wordBlock 24 35 0x72a0f698b5adab40adab414bb845adc5c1adcc52f6cc5394053c640a6a8910d71210d792298a6429ea892e8c642ee4c93547494e1cd2530689530749535712598a89598ba4621cd2626a8972e4c97423647423a4868cd286bc6497071298aba4a13c64a14749c0d712⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified17 : doubleK4RevModes.m362.check models[12]! input17 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix021111.fits (by decide +kernel)

def input18 : Chunk := ⟨0,
      wordBlock 24 25 0x290b632de4894d9d955206895206ce5256d25b59127264897698d276a264848d12848d9584bda49686ce96b2649b0a899b2b63a01cd2a03da4a93264bb4489c02ba4c04749cda264cdc489⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified18 : doubleK4RevModes.m308.check models[12]! input18 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix02121.fits (by decide +kernel)

def input19 : Chunk := ⟨0,
      wordBlock 24 21 0x268c64268cd226c0ce4991954b0a894b0b646e64896e9cd26e9d126ea2646ee4c99286ce930712930749932163b446ceb53264b74749d82b63d8d912d9aba4⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified19 : doubleK4RevModes.m59540.check models[12]! input19 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix02121.fits (by decide +kernel)

def input20 : Chunk := ⟨0,
      wordBlock 24 39 0xc0ab1bc0c636c5a1a5c5c1adcc52f6053c640a6a8910d712298a8929ea892e8c643547494e0cd24e1cd2530749535712598a89598ba4599992621cd2626a8972e4c97418d27423a4868c64868cd286bc6497071297074998aba4a13c64a14749ab3364b818d2b844c9c0d712c5d992cc23a4cc4549⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified20 : doubleK4RevModes.m59378.check models[12]! input20 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix021111.fits (by decide +kernel)

def input21 : Chunk := ⟨0,
      wordBlock 24 33 0x98b5ada13c2dab414bb845adc0ab1bc0d636c5c1adcc52f6053c64053d640a6ac910d792298ba429ea892e8cd22ee4c93547494e1cd2530689535712598a64598a89621cd2626a897418d2742364868cd286bc6497068997071297336498aba4a13c64⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified21 : doubleK4RevModes.m20012.check models[12]! input21 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix021111.fits (by decide +kernel)

def input22 : Chunk := ⟨0,
      wordBlock 24 35 0xab414bb835adc0ab1bc0c636c5a1a5cc52f6053c640a6ac910d792298a89298ba42e8d123547494e1cd2530689598a64598a89598ba4599992621cd2626a8972e4c97418d2741992742364868c64868cd297068997071297074998aba4a13c64ab3364b818d2cc4549⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified22 : doubleK4RevModes.m6890.check models[12]! input22 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix021111.fits (by decide +kernel)

def input23 : Chunk := ⟨0,
      wordBlock 24 27 0x4991954b0a894b0b634b0b646c23a46e64896e64c96e9cd26ea2649286c99286ce928712932163b446ceb53264b54749b71912b73364b74749d844c9d84549d858d2d8aba4d8d912d9aba4d9c489d9d992⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified23 : doubleK4RevModes.m572.check models[12]! input23 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix02112.fits (by decide +kernel)

def input24 : Chunk := ⟨0,
      wordBlock 24 31 0xc0ab1bc5c1adcc52f6053c640a6ac910d712298ba429ea892e8c642e8d123547494e1cd2530749598a6459d992621cd2626a8972e4c97419927423a486bc6497068997071298aba4ab3364b818d2b84549c0d712c5d992cc2364cc4549⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified24 : doubleK4RevModes.m410.check models[12]! input24 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix02121.fits (by decide +kernel)

def input25 : Chunk := ⟨0,
      wordBlock 24 36 0x98b5adb845adc5a1a5cc52f6053d640a6a8910d712298ba429ea892e8d123507494e1cd2530749535712598a64599992621cd27418d27423a4868c64868cd286bc64970689972364988ba4a13c64a13d64a14749ab3364b818d2b844c9c0aba4c0d712cc2364cc23a4cc4549⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified25 : doubleK4RevModes.m59324.check models[12]! input25 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix021111.fits (by decide +kernel)

def input26 : Chunk := ⟨0,
      wordBlock 24 27 0x4991954b0a894b0b634b0b646c23a46e64896e64c96e9cd26ea2649286c99286ce928712932163b446ceb53264b54749b71912b73364b74749d844c9d84549d858d2d8aba4d8d912d9aba4d9c489d9d992⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified26 : doubleK4RevModes.m518.check models[12]! input26 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix02112.fits (by decide +kernel)

def input27 : Chunk := ⟨0,
      wordBlock 24 35 0x72a0f698b5adab414bb845adc5c1adcc52f6053c640a6a8910d71210d792298ba429ea892ee4c93547494e1cd2530689535712598a6459d992626a89626ac9742364868d1286bc6497071297074997336498aba4a13c64a14749b818d2c0aba4c0d712c5d992cc4549⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified27 : doubleK4RevModes.m356.check models[12]! input27 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix021111.fits (by decide +kernel)

def groups : List ChunkGroup := [⟨doubleK4RevModes.m65720,[input0]⟩,⟨doubleK4RevModes.m26354,[input1]⟩,⟨doubleK4RevModes.m13232,[input2]⟩,⟨doubleK4RevModes.m6914,[input3]⟩,⟨doubleK4RevModes.m2540,[input4]⟩,⟨doubleK4RevModes.m1082,[input5]⟩,⟨doubleK4RevModes.m6752,[input6]⟩,⟨doubleK4RevModes.m65666,[input7]⟩,⟨doubleK4RevModes.m2486,[input8]⟩,⟨doubleK4RevModes.m6698,[input9]⟩,⟨doubleK4RevModes.m20180,[input10]⟩,⟨doubleK4RevModes.m20018,[input11]⟩,⟨doubleK4RevModes.m578,[input12]⟩,⟨doubleK4RevModes.m59330,[input13]⟩,⟨doubleK4RevModes.m19964,[input14]⟩,⟨doubleK4RevModes.m6842,[input15]⟩,⟨doubleK4RevModes.m524,[input16]⟩,⟨doubleK4RevModes.m362,[input17]⟩,⟨doubleK4RevModes.m308,[input18]⟩,⟨doubleK4RevModes.m59540,[input19]⟩,⟨doubleK4RevModes.m59378,[input20]⟩,⟨doubleK4RevModes.m20012,[input21]⟩,⟨doubleK4RevModes.m6890,[input22]⟩,⟨doubleK4RevModes.m572,[input23]⟩,⟨doubleK4RevModes.m410,[input24]⟩,⟨doubleK4RevModes.m59324,[input25]⟩,⟨doubleK4RevModes.m518,[input26]⟩,⟨doubleK4RevModes.m356,[input27]⟩]

theorem checked : groups.all (fun g => g.check models[12]!) = true := by
  simp [groups,ChunkGroup.check,verified0,verified1,verified2,verified3,verified4,verified5,verified6,verified7,verified8,verified9,verified10,verified11,verified12,verified13,verified14,verified15,verified16,verified17,verified18,verified19,verified20,verified21,verified22,verified23,verified24,verified25,verified26,verified27]

theorem span65720 : doubleK4RevModes.m65720.Span models[12]! 0 1 :=
  (ModeRow.Span.leaf input0 verified0)

theorem span26354 : doubleK4RevModes.m26354.Span models[12]! 0 1 :=
  (ModeRow.Span.leaf input1 verified1)

theorem span13232 : doubleK4RevModes.m13232.Span models[12]! 0 1 :=
  (ModeRow.Span.leaf input2 verified2)

theorem span6914 : doubleK4RevModes.m6914.Span models[12]! 0 1 :=
  (ModeRow.Span.leaf input3 verified3)

theorem span2540 : doubleK4RevModes.m2540.Span models[12]! 0 1 :=
  (ModeRow.Span.leaf input4 verified4)

theorem span1082 : doubleK4RevModes.m1082.Span models[12]! 0 1 :=
  (ModeRow.Span.leaf input5 verified5)

theorem span6752 : doubleK4RevModes.m6752.Span models[12]! 0 1 :=
  (ModeRow.Span.leaf input6 verified6)

theorem span65666 : doubleK4RevModes.m65666.Span models[12]! 0 1 :=
  (ModeRow.Span.leaf input7 verified7)

theorem span2486 : doubleK4RevModes.m2486.Span models[12]! 0 1 :=
  (ModeRow.Span.leaf input8 verified8)

theorem span6698 : doubleK4RevModes.m6698.Span models[12]! 0 1 :=
  (ModeRow.Span.leaf input9 verified9)

theorem span20180 : doubleK4RevModes.m20180.Span models[12]! 0 1 :=
  (ModeRow.Span.leaf input10 verified10)

theorem span20018 : doubleK4RevModes.m20018.Span models[12]! 0 1 :=
  (ModeRow.Span.leaf input11 verified11)

theorem span578 : doubleK4RevModes.m578.Span models[12]! 0 1 :=
  (ModeRow.Span.leaf input12 verified12)

theorem span59330 : doubleK4RevModes.m59330.Span models[12]! 0 1 :=
  (ModeRow.Span.leaf input13 verified13)

theorem span19964 : doubleK4RevModes.m19964.Span models[12]! 0 1 :=
  (ModeRow.Span.leaf input14 verified14)

theorem span6842 : doubleK4RevModes.m6842.Span models[12]! 0 1 :=
  (ModeRow.Span.leaf input15 verified15)

theorem span524 : doubleK4RevModes.m524.Span models[12]! 0 1 :=
  (ModeRow.Span.leaf input16 verified16)

theorem span362 : doubleK4RevModes.m362.Span models[12]! 0 1 :=
  (ModeRow.Span.leaf input17 verified17)

theorem span308 : doubleK4RevModes.m308.Span models[12]! 0 1 :=
  (ModeRow.Span.leaf input18 verified18)

theorem span59540 : doubleK4RevModes.m59540.Span models[12]! 0 1 :=
  (ModeRow.Span.leaf input19 verified19)

theorem span59378 : doubleK4RevModes.m59378.Span models[12]! 0 1 :=
  (ModeRow.Span.leaf input20 verified20)

theorem span20012 : doubleK4RevModes.m20012.Span models[12]! 0 1 :=
  (ModeRow.Span.leaf input21 verified21)

theorem span6890 : doubleK4RevModes.m6890.Span models[12]! 0 1 :=
  (ModeRow.Span.leaf input22 verified22)

theorem span572 : doubleK4RevModes.m572.Span models[12]! 0 1 :=
  (ModeRow.Span.leaf input23 verified23)

theorem span410 : doubleK4RevModes.m410.Span models[12]! 0 1 :=
  (ModeRow.Span.leaf input24 verified24)

theorem span59324 : doubleK4RevModes.m59324.Span models[12]! 0 1 :=
  (ModeRow.Span.leaf input25 verified25)

theorem span518 : doubleK4RevModes.m518.Span models[12]! 0 1 :=
  (ModeRow.Span.leaf input26 verified26)

theorem span356 : doubleK4RevModes.m356.Span models[12]! 0 1 :=
  (ModeRow.Span.leaf input27 verified27)

end Seven.GateBits.doubleK4RevRows7
