module

public import Draft.Core.GateRowsData.Suffix011112
public import Draft.Core.GateRowsData.Suffix012111
public import Draft.Core.GateRowsData.Suffix01212
public import Draft.Core.GateRowsData.Suffix01221
public import Draft.Core.GateRowsData.Suffix021111
public import Draft.Core.GateRowsData.Suffix02121
public import Draft.Core.GateRowsData.Suffix02211
public import Draft.Core.GateRowsData.Suffix111111
public import Draft.Core.GateRowsData.doubleK4RevModes
public import Draft.Core.GateBlockSpan

@[expose] public section

/-! # Checked boundary blocks for the doubleK4Rev elementary gate -/

namespace Seven.GateBits.doubleK4RevRows6

def input0 : Chunk := ⟨0,
      wordBlock 24 57 0x5a58f272e51986bc658ebd0297235e9732ac97334498ab1998b3aca13c65a13d62a1466ea14672ab40b5ab412bac3dacb833acb840ceb94435c0aa19c0ab19c5c0abc5d872c5d873c5d883c9a1a5cc414bd0c033d456f2053c4405583305694b0a322e0a52d610d70210e41d29ea4435462e35694b4e1c1d4e52d6535681535702621c1d622a33626a817290d686bc4486bd0298aa3398b5a5a1462eab414bc0aa33c0d702c5a1a5cc52d6⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified0 : doubleK4RevModes.m19966.check models[12]! input0 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input1 : Chunk := ⟨1,
      wordBlock 24 55 0x973366a14435a1474ea54035ab1d1aab3366b344a9b840ceb844f5b845a8b9182bc0aba3c0d310c0d913c1aa74c1c6a9c5d8b0c5d993cc235ecc44f5cc4548cc458dcc45a9cc5354ccc435d0a01ed45394d456d10558700a32a810e518298b9429c08d2ec4702ee5183506663507614e0c8d4e0cca5311135998a859d87072911372a0667468ca868cca86a0669723189732a8988b13ab1113ab408db83561c5c08dc5d870⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified1 : doubleK4RevModes.m19966.check models[12]! input1 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input2 : Chunk := ⟨0,
      wordBlock 24 60 0x988b9198ab19a11b59a13c65a14672ab112bab1b59ab32acab40b5ab410bab4173ab4b4cb3414bb83963b84bacb94435c0cdacc0d782c0d791c0dd95c5a19dc5c0b5c5d873c5d883c9d246cc2da5cc4daccc5344cc5cf2cca21ed0c435d446f2d456d1053c440558330a322e0a52d610b5a510e41d29ea4429ea8135462e35694b4e1c1d4e52d6535681535702621c1d622a33626a817290d686bc4486bd0298b5a5a13c44a1462eb835a5c0aa33c0d702c5a1a5 ++
      wordBlock 24 2 0x86a11e988b11⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified2 : doubleK4RevModes.m6844.check models[12]! input2 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input3 : Chunk := ⟨1,
      wordBlock 24 60 0xb346a9b819abb839a2b844f5b845a8c0ac35c0ada2c0c70ac0c78ac0d711c0dc35c1aa74c5ac74c5c0abc5d195c5d8b0c5d993cc2360cc2374cc434ccc44cdcc4548cc45a9cc52f0cc54d1cc5595cc5d95d0a01ed0c035d0c435d446cad446ced45394d456d105587010e518298b9429c08d2ec4703506664e0c8d531113598b945998a859d87072911372a06672e518868cca86a0669707619723189732a8988b13ab1113ab32a8b83561c5a066c5d870cc5394 ++
      wordBlock 24 8 0x9aaa74a14c35a31d1aa5402bab412bab414eab4b4cb3448d⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified3 : doubleK4RevModes.m6844.check models[12]! input3 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input4 : Chunk := ⟨0,
      wordBlock 24 36 0x26c0754b111e6ea25e6ea31e92a07593071193211eb718abb7192bd844f5d9aa63d9aba3d9c4754206ceac3da2d0c02bd0c435d456d1016b4c0256d125402b254035258da226c0ce4991954a0ad14a101e4b0b4c4b0b636e221e9087a29286ce932163b446ceb5182bd8c435⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified4 : doubleK4RevModes.m526.check models[12]! input4 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011112.fits (by decide +kernel)

def input5 : Chunk := ⟨0,
      wordBlock 24 27 0x6e9d15b7468ed9aa6300bda2016b4c0256d125402b254035258d95258da226c0ce4991954a101e4a102b4b0b4c4b0b636c1d956e221e90a01e90a0359286ce9286d1932163b446ceb5182bd82b63d8c435⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified5 : doubleK4RevModes.m59542.check models[12]! input5 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix01221.fits (by decide +kernel)

def input6 : Chunk := ⟨0,
      wordBlock 24 42 0x298a63298b9129c08e29c0ab2ec47535066235474e4e0c8c53068e53076253111e598a635998ab5999ab621cd5626a8c72911572911e72a07574235e868ccc868d1586a07586a11e97068e97074e97231e98aba3a13c62ab10abab408eab40abab414eb819abb844f5c0aba3c0d711c5a063c5a075c5c0abcc235ecc44f5⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified6 : doubleK4RevModes.m59380.check models[12]! input6 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix012111.fits (by decide +kernel)

def input7 : Chunk := ⟨0,
      wordBlock 24 45 0xb83565cc23a6cc454dcc5396053c62053d620a6a8c0a6acc10d71110d791298a6329c08e29c0ab2ec47535066235474e4e0c8c4e0ccc4e1cd553068e53074e53076253111553115e598a63598a8c598b91598ba35998ab621cd5626a8c72911572a0637419ab868ccc868cd5868d1586a07586a11e97068e97231e988b11ab1115ab408ec5c075⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified7 : doubleK4RevModes.m20014.check models[12]! input7 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix012111.fits (by decide +kernel)

def input8 : Chunk := ⟨0,
      wordBlock 24 48 0x298a63298b9129ea8c2ec4753506623507624e0c8c4e0ccc4e1cd553068e53076253111553115e535711598ba35998ab621cd5626acc72911572911e72a07572a0f572a11e7419ab74235e868ccc868d1586a06386a0f586bc6297068e97074e97231e988b11988b91988ba398aba3a13c62a1474eab10abab111eab115eab408eab40abb819abb844f5c5c075c5c0ab⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified8 : doubleK4RevModes.m6892.check models[12]! input8 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix012111.fits (by decide +kernel)

def input9 : Chunk := ⟨0,
      wordBlock 24 25 0xb718abb7468ed844f5d9aa6300bda2016b4c0256d1250d4c25402b258da226c0ce4991954a0ad14a102b4b0b4c4b0b636c1d956e221e9087a290a01e9286d1932163b446ced82b63d8c435⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified9 : doubleK4RevModes.m574.check models[12]! input9 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix01212.fits (by decide +kernel)

def input10 : Chunk := ⟨0,
      wordBlock 24 45 0x53c62053d620a6a8c0a6acc10d71110d791298a63298b912e8d152ec47535474e53068e53076253111e598a8c5998ab621cd5626a8c72911e72a0757419ab868ccc868d1586a11e97068e97231e97235e988b11a13c62a13d62ab10abab111eab408eab414eb819abb844f5c0aba3c0d711c0d791c5a063c5c075c5c0abc5c1abcc235ecc44f5⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified10 : doubleK4RevModes.m59326.check models[12]! input10 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix012111.fits (by decide +kernel)

def input11 : Chunk := ⟨0,
      wordBlock 24 24 0x13d64026ac9258d95268c64268d1226c0ce498a644991954b0a894b0b636c1d956e64896e9d129286ce928712930689932163b446ceb71912d82b63d8aba4d8d992d9c489d9d992⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified11 : doubleK4RevModes.m184196.check models[12]! input11 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix02211.fits (by decide +kernel)

def input12 : Chunk := ⟨0,
      wordBlock 24 22 0x6ea2f6933561b7195bd9c5ad013d640256d2026ac9258d95268c6426c0ce4991954b0b494b0b636c1d956ee4c99286ce930712b446ceb71912b73364d82b63d9d992⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified12 : doubleK4RevModes.m22358.check models[12]! input12 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix02211.fits (by decide +kernel)

def input13 : Chunk := ⟨0,
      wordBlock 24 24 0x258d95268c64268d1226c0ce4991954b0b494b0b634b0b646c1d956e9d126ea2646ee4c99286ce930712930749932163b446ceb71912b73364b74749d82b63d9aba4d9c489d9d992⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified13 : doubleK4RevModes.m60266.check models[12]! input13 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix02211.fits (by decide +kernel)

def input14 : Chunk := ⟨0,
      wordBlock 24 38 0xa14676ab111bc0ab1bc0c636c5c0adcc52f6cc53940a6ac910d71229ea892e8d122ee4c93507494e0cd2530712535712598a6459d992621cd2626a89626ac972e4c97419927423647423a4868c64973364988ba498aba4a13c64a13d64ab3364b818d2b844c9b84549c0d792c5d992cc4549⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified14 : doubleK4RevModes.m184034.check models[12]! input14 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix021111.fits (by decide +kernel)

def input15 : Chunk := ⟨0,
      wordBlock 24 34 0xa14676ab414bb845adc0ab1bc0c636c5c1adcc52f60a6ac910d792298ba429ea892e8c642ee4c93507493547494e0cd2530712530749599992621cd272e4c97419927423a4868c64868d1286bc6497071297336498aba4a13d64ab3364c0d792c5d992cc4549⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified15 : doubleK4RevModes.m26570.check models[12]! input15 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix021111.fits (by decide +kernel)

def input16 : Chunk := ⟨0,
      wordBlock 24 35 0xb845adc0ab1bc0c636c5c1adcc45adcc52f6cc5394053d640a6ac910d792298a89298ba429ea892e8d122ec4c93507493547494e0cd2530749535712598a89598ba459d992621cd272e4c9741992868c64970712970749973364988ba498aba4a13d64ab3364b84549⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified16 : doubleK4RevModes.m22196.check models[12]! input16 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix021111.fits (by decide +kernel)

def input17 : Chunk := ⟨0,
      wordBlock 24 35 0x98b5adab414bb845adc0c636c5a076c5c076cc52f6cc5394053d640a6ac910d792298a89298ba429ea892ee4c9354749535712598a8959999259d992621cd2626ac972e4c97419927423a4868d12970749972364988ba498aba4a13d64ab3364b81992c5d992cc4549⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified17 : doubleK4RevModes.m60104.check models[12]! input17 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix021111.fits (by decide +kernel)

def input18 : Chunk := ⟨0,
      wordBlock 24 34 0x72a11b74695b98ab1b98b5ada13c2da14676ab414bb8195bb845adc0ab1bc0d636c5c076cc45ad053d640a6ac910d792298ba429ea892e8c642ee4c93547494e1cd2530749535712598a8959d992621cd2741992868d1286bc64970712ab3364b84549cc23a4⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified18 : doubleK4RevModes.m20738.check models[12]! input18 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix021111.fits (by decide +kernel)

def input19 : Chunk := ⟨0,
      wordBlock 24 40 0xab414bb83561b835adc0ab1bc0c636c5a076c5c1adcc52f6cc5394053d640a6ac929ea892e8c642ec4c92ee4c93547494e0cd24e1cd2530749535712598a89598ba459999259d992621cd2626ac972e4c97419927423a4868c64868d1286bc64970712972364973364988ba4a13d64b81992c5d992cc4549⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified19 : doubleK4RevModes.m7616.check models[12]! input19 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix021111.fits (by decide +kernel)

def input20 : Chunk := ⟨0,
      wordBlock 24 22 0x268c6426c0ce4991954b0b636c1d956e1cd26e64c96e9d126ea2649286c99286ce932163b41992b446ceb53364b71912b74749d82b63d8d992d9aba4d9c489d9d992⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified20 : doubleK4RevModes.m1298.check models[12]! input20 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix02121.fits (by decide +kernel)

def input21 : Chunk := ⟨0,
      wordBlock 24 33 0xa13c2dc0d636cc5394298a89298ba429ea892e8c642e8d123547494e1cd2530712530749535712598ba459d992621cd2626ac972e4c97419927423a4868c64868d1286bc6497236497336498aba4a14749ab3364b81992b84549c0aba4c5d992cc4549⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified21 : doubleK4RevModes.m26408.check models[12]! input21 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix02211.fits (by decide +kernel)

def input22 : Chunk := ⟨0,
      wordBlock 24 31 0x72a0f686a11ba14676ab414bb845adc0d636c5c1adcc52f6053d640a6ac910d792298ba429ea892e8c642e8d12354749530749598a8959d992621cd2626ac972e4c97419927423a497071297336498aba4a13d64ab3364b81992c0aba4⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified22 : doubleK4RevModes.m1136.check models[12]! input22 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix02211.fits (by decide +kernel)

def input23 : Chunk := ⟨0,
      wordBlock 24 40 0xa14676c0ab1bc0d636c5c1ad053d640a6ac910d792298a6429ea892e8c642ee4c93507493547494e0cd24e1cd2530689535712598a8959999259d992621cd2626a8972e4c97418d27423a4868d1286bc64970712973364988ba498aba4a13c64a14749ab3364b818d2b81992b844c9c5d992cc2364cc4549⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified23 : doubleK4RevModes.m183980.check models[12]! input23 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix021111.fits (by decide +kernel)

def input24 : Chunk := ⟨0,
      wordBlock 24 38 0xc0c636c5a1a5cc22f6cc45adcc52f6053d640a6ac910d792298ba42ec4c92ee4c93507493547494e0cd24e1cd2530712530749535712598a89598ba459d992621cd272e4c97419927423a4868c64868d1286bc6497071297074997336498aba4a13d64a14749b81992b84549c0d792c5d992⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified24 : doubleK4RevModes.m65882.check models[12]! input24 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix021111.fits (by decide +kernel)

def input25 : Chunk := ⟨0,
      wordBlock 24 35 0x97076198b5a5b845adc0c636c5a076cc45adcc52f6053d640a6ac910d792298a89298ba42e8c642e8d122ec4c92ee4c93507493547494e0cd24e1cd2530749535712598a89598ba459d992626ac97423a4868c64868d1286bc6498aba4a13d64a14749b81992c0d792⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified25 : doubleK4RevModes.m61508.check models[12]! input25 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix021111.fits (by decide +kernel)

def input26 : Chunk := ⟨0,
      wordBlock 24 37 0xa14676ab40adab414bb845adc0ab1bc0c636c0d636c5c1adcc45adcc52f6cc5394053d640a6ac910d792298a89298ba42e8c642e8d122ee4c93507494e0cd24e1cd2530712530749598a89598ba4599992621cd2626ac972e4c97423a4868d1286bc64970712973364988ba498aba4⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified26 : doubleK4RevModes.m22142.check models[12]! input26 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix021111.fits (by decide +kernel)

def input27 : Chunk := ⟨0,
      wordBlock 24 39 0xa11c2da14676ab115bb845adc0ab1bc0c636c0d636c5a076c5c1adcc52f6cc53940a6ac910d792298a892e8c642e8d122ee4c93547494e1cd2530712530749598a89598ba459d992621cd2626ac972e4c9741992868c64868d1286bc64970712970749973364988ba498aba4a13d64cc23a4cc4549⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified27 : doubleK4RevModes.m9020.check models[12]! input27 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix021111.fits (by decide +kernel)

def input28 : Chunk := ⟨0,
      wordBlock 24 37 0x98b5ada14676ab414bb845adc0d636c5a1a5c5c076c5c1adcc45adcc52f6053d640a6ac910d792298a89298ba42e8c642e8d122ec4c94e0cd2530712598a89599992621cd2626ac972e4c97419927423a4868c64868d1286bc6497071297236498aba4a13d64ab3364b81992b84549⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified28 : doubleK4RevModes.m60050.check models[12]! input28 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix021111.fits (by decide +kernel)

def input29 : Chunk := ⟨0,
      wordBlock 24 25 0xbda400d792013d64016b490256d2026ac9258d95268c6426c0ce4991954a0ac94b0b636c1d956c23a46e64c96e9d129286c9930712930749b41992b446ceb53364d82b63d84549d8d992⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified29 : doubleK4RevModes.m2702.check models[12]! input29 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix02121.fits (by decide +kernel)

def groups : List ChunkGroup := [⟨doubleK4RevModes.m19966,[input0]⟩,⟨doubleK4RevModes.m19966,[input1]⟩,⟨doubleK4RevModes.m6844,[input2]⟩,⟨doubleK4RevModes.m6844,[input3]⟩,⟨doubleK4RevModes.m526,[input4]⟩,⟨doubleK4RevModes.m59542,[input5]⟩,⟨doubleK4RevModes.m59380,[input6]⟩,⟨doubleK4RevModes.m20014,[input7]⟩,⟨doubleK4RevModes.m6892,[input8]⟩,⟨doubleK4RevModes.m574,[input9]⟩,⟨doubleK4RevModes.m59326,[input10]⟩,⟨doubleK4RevModes.m184196,[input11]⟩,⟨doubleK4RevModes.m22358,[input12]⟩,⟨doubleK4RevModes.m60266,[input13]⟩,⟨doubleK4RevModes.m184034,[input14]⟩,⟨doubleK4RevModes.m26570,[input15]⟩,⟨doubleK4RevModes.m22196,[input16]⟩,⟨doubleK4RevModes.m60104,[input17]⟩,⟨doubleK4RevModes.m20738,[input18]⟩,⟨doubleK4RevModes.m7616,[input19]⟩,⟨doubleK4RevModes.m1298,[input20]⟩,⟨doubleK4RevModes.m26408,[input21]⟩,⟨doubleK4RevModes.m1136,[input22]⟩,⟨doubleK4RevModes.m183980,[input23]⟩,⟨doubleK4RevModes.m65882,[input24]⟩,⟨doubleK4RevModes.m61508,[input25]⟩,⟨doubleK4RevModes.m22142,[input26]⟩,⟨doubleK4RevModes.m9020,[input27]⟩,⟨doubleK4RevModes.m60050,[input28]⟩,⟨doubleK4RevModes.m2702,[input29]⟩]

theorem checked : groups.all (fun g => g.check models[12]!) = true := by
  simp [groups,ChunkGroup.check,verified0,verified1,verified2,verified3,verified4,verified5,verified6,verified7,verified8,verified9,verified10,verified11,verified12,verified13,verified14,verified15,verified16,verified17,verified18,verified19,verified20,verified21,verified22,verified23,verified24,verified25,verified26,verified27,verified28,verified29]

theorem span19966 : doubleK4RevModes.m19966.Span models[12]! 0 2 :=
  ((ModeRow.Span.leaf input0 verified0).append (ModeRow.Span.leaf input1 verified1))

theorem span6844 : doubleK4RevModes.m6844.Span models[12]! 0 2 :=
  ((ModeRow.Span.leaf input2 verified2).append (ModeRow.Span.leaf input3 verified3))

theorem span526 : doubleK4RevModes.m526.Span models[12]! 0 1 :=
  (ModeRow.Span.leaf input4 verified4)

theorem span59542 : doubleK4RevModes.m59542.Span models[12]! 0 1 :=
  (ModeRow.Span.leaf input5 verified5)

theorem span59380 : doubleK4RevModes.m59380.Span models[12]! 0 1 :=
  (ModeRow.Span.leaf input6 verified6)

theorem span20014 : doubleK4RevModes.m20014.Span models[12]! 0 1 :=
  (ModeRow.Span.leaf input7 verified7)

theorem span6892 : doubleK4RevModes.m6892.Span models[12]! 0 1 :=
  (ModeRow.Span.leaf input8 verified8)

theorem span574 : doubleK4RevModes.m574.Span models[12]! 0 1 :=
  (ModeRow.Span.leaf input9 verified9)

theorem span59326 : doubleK4RevModes.m59326.Span models[12]! 0 1 :=
  (ModeRow.Span.leaf input10 verified10)

theorem span184196 : doubleK4RevModes.m184196.Span models[12]! 0 1 :=
  (ModeRow.Span.leaf input11 verified11)

theorem span22358 : doubleK4RevModes.m22358.Span models[12]! 0 1 :=
  (ModeRow.Span.leaf input12 verified12)

theorem span60266 : doubleK4RevModes.m60266.Span models[12]! 0 1 :=
  (ModeRow.Span.leaf input13 verified13)

theorem span184034 : doubleK4RevModes.m184034.Span models[12]! 0 1 :=
  (ModeRow.Span.leaf input14 verified14)

theorem span26570 : doubleK4RevModes.m26570.Span models[12]! 0 1 :=
  (ModeRow.Span.leaf input15 verified15)

theorem span22196 : doubleK4RevModes.m22196.Span models[12]! 0 1 :=
  (ModeRow.Span.leaf input16 verified16)

theorem span60104 : doubleK4RevModes.m60104.Span models[12]! 0 1 :=
  (ModeRow.Span.leaf input17 verified17)

theorem span20738 : doubleK4RevModes.m20738.Span models[12]! 0 1 :=
  (ModeRow.Span.leaf input18 verified18)

theorem span7616 : doubleK4RevModes.m7616.Span models[12]! 0 1 :=
  (ModeRow.Span.leaf input19 verified19)

theorem span1298 : doubleK4RevModes.m1298.Span models[12]! 0 1 :=
  (ModeRow.Span.leaf input20 verified20)

theorem span26408 : doubleK4RevModes.m26408.Span models[12]! 0 1 :=
  (ModeRow.Span.leaf input21 verified21)

theorem span1136 : doubleK4RevModes.m1136.Span models[12]! 0 1 :=
  (ModeRow.Span.leaf input22 verified22)

theorem span183980 : doubleK4RevModes.m183980.Span models[12]! 0 1 :=
  (ModeRow.Span.leaf input23 verified23)

theorem span65882 : doubleK4RevModes.m65882.Span models[12]! 0 1 :=
  (ModeRow.Span.leaf input24 verified24)

theorem span61508 : doubleK4RevModes.m61508.Span models[12]! 0 1 :=
  (ModeRow.Span.leaf input25 verified25)

theorem span22142 : doubleK4RevModes.m22142.Span models[12]! 0 1 :=
  (ModeRow.Span.leaf input26 verified26)

theorem span9020 : doubleK4RevModes.m9020.Span models[12]! 0 1 :=
  (ModeRow.Span.leaf input27 verified27)

theorem span60050 : doubleK4RevModes.m60050.Span models[12]! 0 1 :=
  (ModeRow.Span.leaf input28 verified28)

theorem span2702 : doubleK4RevModes.m2702.Span models[12]! 0 1 :=
  (ModeRow.Span.leaf input29 verified29)

end Seven.GateBits.doubleK4RevRows6
