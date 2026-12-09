module

public import Draft.Core.GateRowsData.Suffix011112
public import Draft.Core.GateRowsData.Suffix012111
public import Draft.Core.GateRowsData.Suffix01212
public import Draft.Core.GateRowsData.Suffix01221
public import Draft.Core.GateRowsData.Suffix111111
public import Draft.Core.GateRowsData.cubeModes
public import Draft.Core.GateBlockSpan

@[expose] public section

/-! # Checked boundary blocks for the cube elementary gate -/

namespace Seven.GateBits.cubeRows47

def input0 : Chunk := ⟨1,
      wordBlock 24 56 0xab4543ac5d13af5541b35543b83d61b99444ba00eeba042eba30eaba30eec1a0e9c226b1c2c302c45693c8e19dc9e384cc5691cc816ecc819dccc169cd5173cd5174ce0173ce0233d0e654d1e3a2d4668dd4e19dd4e1aa06256906356908c8da08e8da1153b429eb222ec4032ec54335e4054f58035998065998c6705a4c706a4c7291747291b486bd519722059723859ab206a83d22a86d22ab40daab419ac45691c5a0e9c5a169⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified0 : cubeModes.m236938.check models[7]! input0 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input1 : Chunk := ⟨0,
      wordBlock 24 41 0x77219d77289d990233991a5ca8cd2aa8e19da9ed2aaa30eeb880eeb990eeb9946eba00eeba342ec226b1c29654c5515cc55173c556b1c62171c626b1c630eec630f1c6b171cd5233ce0173ce0233cec173cec233cec33328e7942c842e34842e34e7944d081d4d5d61515d6171e1aa863aca960233bab0f1cf515c⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified1 : cubeModes.m118840.check models[7]! input1 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011112.fits (by decide +kernel)

def input2 : Chunk := ⟨0,
      wordBlock 24 56 0xa8cd2ba8ed2aaa3d2aab454bb90ca5b9181eb9946eba042bba30eeba346ec45694c45794c55173c5a3a5c626b5c6b0f1c6b0f2c6b6b1cc8656cc881eccc16acd0235cd0333cd5333ce0333cec233cec3320558990a33320a33b210e46c10e56c2ac7b23506b54e0d2b519d6c51ed6c622a48622b0862989062c8907601b57621b5872ad9875ad9988a5e988adea11ca0a11d20a32448a34448b900dec0c650c19320c1a320cc816b⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified2 : cubeModes.m61978.check models[7]! input2 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input3 : Chunk := ⟨1,
      wordBlock 24 60 0x9abd51a34543ab419dab4303ab4543b8846eb900f1b9081db910dab9942eb99444b9946eba040dba30eaba30eec0c1aac226b1c29674c43322c4368dc43ae6c45693c5a385c6268dc630f1c636b1cc5221cc5226cc842ecccb1acd5173ce0173ce033306256906356908c8da08e8da1113b429eae229eb222ec4032ec54335e4054f580353578c5998065998c6706a4c7291747291b486bc919722059723859ab206a83d22ab40daab419ac43691c5a0e9c5a169⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified3 : cubeModes.m61978.check models[7]! input3 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input4 : Chunk := ⟨0,
      wordBlock 24 53 0x9abcd6af554bb3554bb9105cb9946eba30f1ba346ec5a361c636b1c9e3a5ccc12acd515ccd5173cd5333cec332d0e1aad1e3a5d46225d463a5d4678ad4e1aa0558990558d90a33320a33b210e46c10e56c2ab7b22ac7b23506b53507b54e0d2b4e0d6b519d6c51ed6c622a48622b086298907621b5872ad9875ad9988a5e988adea11ca0a11d20a32448a34448b900dec0c650c0c690c1a320cc816bccc16b⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified4 : cubeModes.m236452.check models[7]! input4 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input5 : Chunk := ⟨1,
      wordBlock 24 58 0xac5d13ad5d61b35543b990eeba30eaba30eeba30f1ba342eba346ec45693c9e322c9e384cc816ecc8713cc8753ccc169ccc613cd5173ce0233cec302d06654d0e654d1e385d1e3a2d4668dd46794d4e19dd4e1aad5a385d5e20506256906356908c8da08e8da1113b41153b429eb222ec4032ec54335a40535e4054f580353564c5998065998c6706a4c7291747291b486bc9186bd519723859a92069ab206a83d22ab40daab419ac5a0e9c5a169⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified5 : cubeModes.m236452.check models[7]! input5 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input6 : Chunk := ⟨0,
      wordBlock 24 40 0x74e19d77219d77289d95aca1990233991a5ca8cd2aa8e0eaa8e19ca9e0eaa9ed2ab8846eb9942eb9946eba00eeba30eeba346ec620f1c626b1c630eec636b1c6b171cd5171cd5173cd5233cd5333ce0233ce0333cec173cec233cec33334842e34e794515d6159081d75e1aa9a02339a3acabab0f1cf515c⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified6 : cubeModes.m118354.check models[7]! input6 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011112.fits (by decide +kernel)

def input7 : Chunk := ⟨0,
      wordBlock 24 55 0x9abc56ab450bb83ce1b8846eb90233b90235b9181eb9946eba042bba046eba30eeba30f2ba342ec45694c5a2a5cc570bcc5754cc881dcc881eccc12bccc16acd515ccd5233ce0235ce0333cec233cec332cec3330558990558d90a33320a33b210e46c10e56c2ab7b22ac7b23506b54e0d2b519d6c622a48622b0862989062c8907601b5872ad9988a5e988adea11d20a32448a34448b900dec0c690c19320cc816bccc16b⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified7 : cubeModes.m61492.check models[7]! input7 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input8 : Chunk := ⟨1,
      wordBlock 24 59 0xb9081db90c26b90c66b90ce6b91ce6b990eeba30eeba30f1ba342eba346ec43ae6c5aae1c6268dc630f1cc5613cc5753cc842eccc12accc16accc713ccc753cccb1acd5171cd5174cd5233ce0173ce0233cec233cec30206256906356908c8da08e8da1113b41153b429eae229eb222ec4032ec54335e4054f580353564c53578c5998065998c6706a4c7291747291b486bc9186bd519722059723859a9206a83d22ab40daab419ac45691c5a0e9c5a169⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified8 : cubeModes.m61492.check models[7]! input8 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input9 : Chunk := ⟨0,
      wordBlock 24 37 0x6a30ee8f4b0aa43ca1a55173a7515cad5173af515cb05d54b05d61b15173b15d61c86794c8e19dd0e19dd0e654d1e1aad4678ad46794d4e19dd4e794255ae125aae126b6b149ed2a4a378a4a3d2a4b478a6e01736ec17390ea5c90ed54929d54935a5cb5019db7219dd880eed990ee⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified9 : cubeModes.m354388.check models[7]! input9 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011112.fits (by decide +kernel)

def input10 : Chunk := ⟨0,
      wordBlock 24 60 0x991ade9a92339a9a609ab235ac554bb3519cb8340ab8342eb900f2b900f5b99468b9946cba040bba346ec55173c636b1c9e1aacc515ccc5221cc5321cc8159cd5333cec332d05654d0e19dd463a5d4678ad4e19dd4e1aad5e1aad5e3a50558990a33320a33b210e46c10e56c2ab7b22ac7b23506b53507b54e0d2b4e0d6b519d6c51ed6c622b086298907601b57621b5872ad9875ad9988a5e988adea11d20a32448a34448b910dec0c650c0c690c19320ccc16b ++
      wordBlock 24 1 0x972ca5⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified10 : cubeModes.m236290.check models[7]! input10 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input11 : Chunk := ⟨1,
      wordBlock 24 60 0x999ae69a92339abacaab419dac5d13ac5d53ad5d61af5541b8846eb9040db910dab9144cb9942eb99444ba040dba30f1ba342eba346ec19326c430eec6268dc636b1c9e384cc8226cc8303ccc169ccc322ce0233d0664cd4668dd4678cd4e19dd4e1aad5e38506256906356908c8da1153b429eae22ec40335a40535e4054f48034f580353564c53578c5998065998c6706a4c7291747291b486bc9186bd519722059723859ab206a83d22ab419ac45691c5a169 ++
      wordBlock 24 1 0x999a66⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified11 : cubeModes.m236290.check models[7]! input11 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input12 : Chunk := ⟨0,
      wordBlock 24 60 0xac554bb0554bb05d54b3554bb830eab8342eb8346eb838d6b90225b90233b9040bc0c656c1a321c438d6c4568bc5a0eec5a6b5c863a5c8678acc515ccc5320cc5333cc8225cc881dcc881ed0e794d1e3a5d46225d463a5d4678ad4e1aad5e3a50558d90a333210e46c10e56c2ab7b22ac7b23506b53507b54e0d2b4e0d6b519d6c51ed6c622b0862989062c8907601b5872ad9875ad9988a5e988adea11ca0a11d20a32448a34448b900dec0c650c19320cc816b ++
      wordBlock 24 4 0x9a9a609ab0f29ab2329ab656⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified12 : cubeModes.m179428.check models[7]! input12 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input13 : Chunk := ⟨1,
      wordBlock 24 57 0x972ca19a92339abacaac5d53ad5173ad5d61b830eeb8346eb90405b9040db9081db910eeb9142ec19654c430eec45ae1c8e794cc5173cc5333cc8226cc8333cccb1ad0e19cd1e385d1e3a2d4678dd46794d4e19dd5e38506256908c8da08e8da1113b41153b429eae229eb222ec4032ec54335a40535e4054f48034f580353564c53578c599806706a4c7291b486bc919723859a92069ab206a83d22ab40dac43691c45691c5a0e9c5a169⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified13 : cubeModes.m179428.check models[7]! input13 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input14 : Chunk := ⟨0,
      wordBlock 24 42 0x57289d66b171686aca6a3aca6ab0f17a3aca834b0a8ac3338b4aca8ec2338f4b0aa43d61a55ca1a7515cad5173ad5d61b1119cb15173b15d61c8e794d05794d0e19dd0e654d0e794d1e1aad4e19dd4e7942556b125aae126b6b149ed2a4a3d2a4b478a6e01736ec17390ea5c90ed54935a5cb5019db7219dd880eed990ee⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified14 : cubeModes.m354334.check models[7]! input14 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011112.fits (by decide +kernel)

def input15 : Chunk := ⟨0,
      wordBlock 24 59 0x9aba569abad6ab4d0baf515caf554bb900f2b90433b9145cb9946cb9946eba040bba30f1ba346ec4514bc5a6a5c63171c6b6b1cc5221cc832bcd0225cd515ccd5173cd5333cec332d0678ad46225d4678ad4e19d0558990558d90a33320a33b210e46c10e56c2ab7b22ac7b23506b53507b54e0d2b4e0d6b519d6c51ed6c622a48622b086298907601b5872ad9875ad9988a5e988adea11ca0a11d20a34448b900dec0c650c19320c1a320cc816bccc16b⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified15 : cubeModes.m236236.check models[7]! input15 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input16 : Chunk := ⟨1,
      wordBlock 24 60 0x9a9a74ad5173ad5d61b900f1b910dcb910e6b91474b990eeba040dba046eba30eeba342ec2c302c45153c5a0eec9e1aacc5151cc8153cc821dcc822eccc16accc213cd0333cd5233d0e15cd0e19dd0e794d1e1aad1e385d4e19dd4e1aad4e794d5a385d5e3a206256906356908c8da08e8da1113b41153b429eb222ec4032ec54335e4054f580353578c5998065998c6706a4c7291747291b486bc919722059723859a92069ab206a83d22ab419ac45691c5a169 ++
      wordBlock 24 1 0x999ae6⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified16 : cubeModes.m236236.check models[7]! input16 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input17 : Chunk := ⟨0,
      wordBlock 24 55 0x9a92339a9ad69ab2359aba56a863a5ab4d0baf515caf554bb05d54b15173b900f1b90425b90433b9145cb918dec1a321c1a6a5c438d6c4568bc5aae1cc5b0bcc8216cc881dcccb18d05794d4678ad4e19dd5a3a5d5e1aad5e2250558990558d90a33320a33b210e46c10e56c2ac7b23506b54e0d2b4e0d6b519d6c622a4862989062c8907601b5875ad9988adea11d20a32448a34448b900dec0c650c19320c1a320ccc16b⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified17 : cubeModes.m179374.check models[7]! input17 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input18 : Chunk := ⟨1,
      wordBlock 24 60 0x988add9a92339a94469ab202ad5d61af5543b15d61b8344ab900ddb900e6b900f1b90226b90233b90433b9081db910dab91226c43ae6c5a685cc5321cc8153cc822ecc8313cc842eccc169ccc813d4678dd4e19cd4e794d5e20506256906356908c8da08e8da1113b41153b429eae229eb222ec4032ec54335a4054f48034f580353564c53578c5998c6706a4c7291747291b486bc919723859a92069ab206a83d22ab40daab419ac43691c45691c5a0e9c5a169 ++
      wordBlock 24 1 0x97278d⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified18 : cubeModes.m179374.check models[7]! input18 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input19 : Chunk := ⟨0,
      wordBlock 24 19 0x59081d705a6175e1aa7601ae94ecaa9a02339a3acaaab0f1b900f3c4368acc815d28eb1c51567161aa617191ae863caaa29d14c3468ac7215d⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified19 : cubeModes.m295252.check models[7]! input19 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix01221.fits (by decide +kernel)

def input20 : Chunk := ⟨0,
      wordBlock 24 43 0x829d14a3468aad015dc1aa6106356e08e8dc08e8dd0a333110e56a1153b11153b32ab7b12ac7b32d0b1d2d5b2135e42a4e0d2e4f581c519d6e51ed6a5a364a629894706a4a7468147601b3872add988a5d9ab231a3444aa83d21b8340ac45694cc5221cc816e2d5b1c5a3671705a617601ae94ecaaa86d14b900f3c4368acc815d⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified20 : cubeModes.m238390.check models[7]! input20 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix012111.fits (by decide +kernel)

def input21 : Chunk := ⟨0,
      wordBlock 24 21 0x2d5b1c34842e34e794515d6159081d5a367175e1aa7601ae94ecaa9a02339a3acab900f3bab0f1cc815dcf515c61aa617191aea29d14aac0f3c3468ac7215d⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified21 : cubeModes.m120292.check models[7]! input21 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix01212.fits (by decide +kernel)

def input22 : Chunk := ⟨0,
      wordBlock 24 46 0x5589c06356e08e8dd0a333110e46a10e56a1153b11153b32ab7b12ac7b32d0b1d2d5b213506b335e42a4e0d2e4f581c519d6e51ed6a5a06735a364a706a4a7468147468947601b37621b1872add875adc94ec94988a5d9ab231a83d21b8340ab8344ab910dcc45694cc5221cc5321cc816e2d5b1c5a3671705a6194ecaaa86d14b900f3c4368acc815d⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified22 : cubeModes.m80926.check models[7]! input22 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix012111.fits (by decide +kernel)

def input23 : Chunk := ⟨0,
      wordBlock 24 41 0xa550f3ac5d14c1aa61d4668ad481ae08e8dd0a33b110e46a10e56a1153b32ac7b32d0b1d3506b335e42a4f581c519d6e5a0673629894706a4a746814872add875adc948cae988a5d9ab231a3444aa83d21b8340ab8344ac1a321c45694cc5221cc53212d5b1c5a3671705a617601aea86d14b900f3c4368acc815d⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified23 : cubeModes.m185902.check models[7]! input23 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix012111.fits (by decide +kernel)

def input24 : Chunk := ⟨0,
      wordBlock 24 42 0x4f5b1c629d1487215d9ab671a0ccaaa3468aaa31aec1aa61c22671c550f306356a08e8dc0a33b110e46a10e56a1153b11153b32d5b213506b335e42a4f581c519d6e5a364a6298947468147601b3872add875adc94ec94988a5d9ab231a83d21b8340a2d5b1c5a3671705a617601ae94ecaaa86d14b900f3c4368acc815d⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified24 : cubeModes.m67804.check models[7]! input24 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix012111.fits (by decide +kernel)

def input25 : Chunk := ⟨0,
      wordBlock 24 22 0x5a042e5a367172965474678a94889d94ecaa97289d98881db83ae1b900f3b91a5cc4368ac5aca1c5ad61cc5d54cccd2a0a31ae10e15d62267174668aa11b1ccc5d14⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified25 : cubeModes.m10942.check models[7]! input25 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix01221.fits (by decide +kernel)

def input26 : Chunk := ⟨0,
      wordBlock 24 20 0x34e794515d6159081d75e1aa9602339a02339a3acaa86d14b900f3bab0f1c4368acc815d28eb1c51567161aa617191ae863caaaac0f3c3468ac7215d⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified26 : cubeModes.m118834.check models[7]! input26 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix01212.fits (by decide +kernel)

def input27 : Chunk := ⟨0,
      wordBlock 24 21 0x9a3a4aa8ed1434842e34e794515d6159081d705a617601ae94ecaa9a02339a3acab900f3c4368acc815d51567161aa617191aea29d14aac0f3c3468ac7215d⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified27 : cubeModes.m118348.check models[7]! input27 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix01212.fits (by decide +kernel)

def input28 : Chunk := ⟨0,
      wordBlock 24 22 0x90ea5da550f3b4640ad191aed83221255ae126b6b12d5b1c4a378a4a3d2a4b478a5a36716ec173705a617601ae90ed54a86d14b7219db900f3c4368acc815dd990ee⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified28 : cubeModes.m354382.check models[7]! input28 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix01212.fits (by decide +kernel)

def input29 : Chunk := ⟨0,
      wordBlock 24 41 0x46368a715a61829d1488ed149aba61a34caaa8ed14c1a671d191ae05589c06356a06356e08e8dd0a33310a33b110e46a10e56a1153b32ac7b32d0b1d3506b33507b335e42a4f581c519d6e5a06735a364a706a4a746814872add875adc948caea83d21c45694cc5221705a617601aea86d14b900f3c4368acc815d⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified29 : cubeModes.m236284.check models[7]! input29 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix012111.fits (by decide +kernel)

def groups : List ChunkGroup := [⟨cubeModes.m236938,[input0]⟩,⟨cubeModes.m118840,[input1]⟩,⟨cubeModes.m61978,[input2]⟩,⟨cubeModes.m61978,[input3]⟩,⟨cubeModes.m236452,[input4]⟩,⟨cubeModes.m236452,[input5]⟩,⟨cubeModes.m118354,[input6]⟩,⟨cubeModes.m61492,[input7]⟩,⟨cubeModes.m61492,[input8]⟩,⟨cubeModes.m354388,[input9]⟩,⟨cubeModes.m236290,[input10]⟩,⟨cubeModes.m236290,[input11]⟩,⟨cubeModes.m179428,[input12]⟩,⟨cubeModes.m179428,[input13]⟩,⟨cubeModes.m354334,[input14]⟩,⟨cubeModes.m236236,[input15]⟩,⟨cubeModes.m236236,[input16]⟩,⟨cubeModes.m179374,[input17]⟩,⟨cubeModes.m179374,[input18]⟩,⟨cubeModes.m295252,[input19]⟩,⟨cubeModes.m238390,[input20]⟩,⟨cubeModes.m120292,[input21]⟩,⟨cubeModes.m80926,[input22]⟩,⟨cubeModes.m185902,[input23]⟩,⟨cubeModes.m67804,[input24]⟩,⟨cubeModes.m10942,[input25]⟩,⟨cubeModes.m118834,[input26]⟩,⟨cubeModes.m118348,[input27]⟩,⟨cubeModes.m354382,[input28]⟩,⟨cubeModes.m236284,[input29]⟩]

theorem checked : groups.all (fun g => g.check models[7]!) = true := by
  simp [groups,ChunkGroup.check,verified0,verified1,verified2,verified3,verified4,verified5,verified6,verified7,verified8,verified9,verified10,verified11,verified12,verified13,verified14,verified15,verified16,verified17,verified18,verified19,verified20,verified21,verified22,verified23,verified24,verified25,verified26,verified27,verified28,verified29]

theorem span236938 : cubeModes.m236938.Span models[7]! 1 2 :=
  (ModeRow.Span.leaf input0 verified0)

theorem span118840 : cubeModes.m118840.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input1 verified1)

theorem span61978 : cubeModes.m61978.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input2 verified2).append (ModeRow.Span.leaf input3 verified3))

theorem span236452 : cubeModes.m236452.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input4 verified4).append (ModeRow.Span.leaf input5 verified5))

theorem span118354 : cubeModes.m118354.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input6 verified6)

theorem span61492 : cubeModes.m61492.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input7 verified7).append (ModeRow.Span.leaf input8 verified8))

theorem span354388 : cubeModes.m354388.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input9 verified9)

theorem span236290 : cubeModes.m236290.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input10 verified10).append (ModeRow.Span.leaf input11 verified11))

theorem span179428 : cubeModes.m179428.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input12 verified12).append (ModeRow.Span.leaf input13 verified13))

theorem span354334 : cubeModes.m354334.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input14 verified14)

theorem span236236 : cubeModes.m236236.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input15 verified15).append (ModeRow.Span.leaf input16 verified16))

theorem span179374 : cubeModes.m179374.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input17 verified17).append (ModeRow.Span.leaf input18 verified18))

theorem span295252 : cubeModes.m295252.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input19 verified19)

theorem span238390 : cubeModes.m238390.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input20 verified20)

theorem span120292 : cubeModes.m120292.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input21 verified21)

theorem span80926 : cubeModes.m80926.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input22 verified22)

theorem span185902 : cubeModes.m185902.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input23 verified23)

theorem span67804 : cubeModes.m67804.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input24 verified24)

theorem span10942 : cubeModes.m10942.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input25 verified25)

theorem span118834 : cubeModes.m118834.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input26 verified26)

theorem span118348 : cubeModes.m118348.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input27 verified27)

theorem span354382 : cubeModes.m354382.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input28 verified28)

theorem span236284 : cubeModes.m236284.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input29 verified29)

end Seven.GateBits.cubeRows47
