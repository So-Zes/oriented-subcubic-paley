module

public import Draft.Core.GateRowsData.Suffix011112
public import Draft.Core.GateRowsData.Suffix011211
public import Draft.Core.GateRowsData.Suffix01122
public import Draft.Core.GateRowsData.Suffix012111
public import Draft.Core.GateRowsData.Suffix01221
public import Draft.Core.GateRowsData.Suffix021111
public import Draft.Core.GateRowsData.Suffix02112
public import Draft.Core.GateRowsData.Suffix02211
public import Draft.Core.GateRowsData.Suffix0222
public import Draft.Core.GateRowsData.Suffix111111
public import Draft.Core.GateRowsData.doubleK4RevModes
public import Draft.Core.GateBlockSpan

@[expose] public section

/-! # Checked boundary blocks for the doubleK4Rev elementary gate -/

namespace Seven.GateBits.doubleK4RevRows0

def input0 : Chunk := ⟨0,
      wordBlock 24 25 0xb7196bd82ad9d9c5b5268d2226c04e26e91a498a4c49d2744b10956e1c956e9d1a6ea2746ea32092864e930691933520b5464eb71890b7191ab73320b746a9d8ab23d9c448d9c4a9d9d890⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified0 : doubleK4RevModes.m7794.check models[12]! input0 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix02211.fits (by decide +kernel)

def input1 : Chunk := ⟨0,
      wordBlock 24 35 0xb8196bb845b5c5a1b5c5d9b2cc4569cc45b5cc53b40568480a529010b520298a4c29c04e2e8d222ec44835064e35464e356848530691535691598a4c598a91599890621c9572a12372e448868c4c868d2286a123970691972320988b2398b520ab1095ab3320c5c04e⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified1 : doubleK4RevModes.m7632.check models[12]! input1 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix021111.fits (by decide +kernel)

def input2 : Chunk := ⟨0,
      wordBlock 24 25 0x626c8572a4d97412dea13646ab136cb8496bc0db03c0dbb4c5c9b2cc24d9056c4c0a5a9110b7222980952eed1a3548484e129053012359da7472a52086804e9736a998a520ab1290c5c848⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified2 : doubleK4RevModes.m13410.check models[12]! input2 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix02112.fits (by decide +kernel)

def input3 : Chunk := ⟨0,
      wordBlock 24 36 0x98abb4a11d6ca14769b83569b845b5c0abb4c0d7b2c5a1b5c5c1b5cc4569cc45b5cc53b40568480a529010b520298a4c29ea4c2e8d222ec44835064e35464e4e0c954e1c95530691530722535691598a9159989072e448868c4c86bd22972320988b2398ab23ab3320c5d890⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified3 : doubleK4RevModes.m9036.check models[12]! input3 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix021111.fits (by decide +kernel)

def input4 : Chunk := ⟨0,
      wordBlock 24 36 0xb818dab8196bb84569b845b5c0abb4c0d7b2c5d9b2cc22decc4569cc53b40568480a529010b520298a9129c04e29ea4c2e8d222ec4483568484e0c954e1c95530691535691598a4c59989072a12372e448868c4c868d2286bd22970691970722972320988b23a1464eab3320⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified4 : doubleK4RevModes.m7578.check models[12]! input4 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix021111.fits (by decide +kernel)

def input5 : Chunk := ⟨0,
      wordBlock 24 25 0x74136c98a5b5a13646a13769ab136cb849b2c0db03c0dbb4c5c9b2cc25b5056c4c0a5a9110b72229804e2980952eed1a3548484e129053009559da7472a52086812397372298a520c5c848⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified5 : doubleK4RevModes.m13248.check models[12]! input5 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix02112.fits (by decide +kernel)

def input6 : Chunk := ⟨0,
      wordBlock 24 15 0xa03769a9136cbb4908c05bb4cda4a0cda5b504ed1a095a742dec4c36c8484d929052009584812396b7229b2520⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified6 : doubleK4RevModes.m13194.check models[12]! input6 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix0222.fits (by decide +kernel)

def input7 : Chunk := ⟨0,
      wordBlock 24 17 0x6e64856ea2749334a9b7191ad8d903d9c4a900db03013646026c8525016326ed1a49da744a00ce6eed1a908195b53646d9da74⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified7 : doubleK4RevModes.m13620.check models[12]! input7 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix01122.fits (by decide +kernel)

def input8 : Chunk := ⟨0,
      wordBlock 24 32 0x6ead1a93071ab74732d9aa990e34a9210b634206ce808d958b2b63c9d24600eb03015646023c85258d9526c0ce26e90326e91a49d24649d2744b0b636c1d956e64856ea2749321639334859334a9b446ceb53246b7191ad82b63d8d903d9c4a9⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified8 : doubleK4RevModes.m9246.check models[12]! input8 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011211.fits (by decide +kernel)

def input9 : Chunk := ⟨0,
      wordBlock 24 30 0xe648515324618d90339e48557191a5759038eb246b346a9c9aa74c9d27400eb03015646023c85258d9526c0ce26e90326e91a49919549d2464b0b636e9d1a6ea2749286ce9321639334859334a9b7191ab746a9d9aa74d9c4a9⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified9 : doubleK4RevModes.m7788.check models[12]! input9 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011211.fits (by decide +kernel)

def input10 : Chunk := ⟨0,
      wordBlock 24 38 0x5354855994a9621aa972971a72a71a72e1037429637462ce7466ce86a91a86ad1a98a91a98b90398bb03a13b63a14c74ab1aa9ab3103ab3b63ab4aa9b81595b83963c0a71ac5ac74c5cc74c5d085c5dc85cc42cecc5d952981952eed1a53016359da74626c858680ce9736a9a13646c0db03⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified10 : doubleK4RevModes.m13458.check models[12]! input10 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011112.fits (by decide +kernel)

def input11 : Chunk := ⟨0,
      wordBlock 24 42 0x35462935681a4e1c1a4e523453074e53111553115e535686598ba35999ab621cd5622a19622a3472a06372e50574235e868cd586a0f586bd0597068e973286988ba398aa1998aa3498b429a11c1aa11c2ca13c2ca1474eab1115ab115eab3286ab408eb819abc0aba3c0c629c0c632c0d632c5c08ec5c1abc5d843cc44f5⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified11 : doubleK4RevModes.m9084.check models[12]! input11 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input12 : Chunk := ⟨1,
      wordBlock 24 43 0x3569484e0c8c5998ab59d88359d990621cac626a83626a8c72911e72a07572e44572e5197418d07423a07468c8868c6286a07586a11e86bc4586bc6297071197231e973306973360988b11a13c45a13c62a14672ab10abab111eab32acab3306ab3360ab40abb818d0b84548c0d706c5c075c5c0abcc2360cc44c8cc52d0cc5390⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified12 : doubleK4RevModes.m9084.check models[12]! input12 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input13 : Chunk := ⟨0,
      wordBlock 24 46 0x29ea4335474e3568434e0cd54e1c2c4e523453074e53111553115e59d843621c2c621cd5622a19622a347290d572a06372e50574235e868cd586a0f586bd0597068e97328698aa1998aa3498aba398b42998b505a11c1aa11c2ca13c2ca14632a1474eab1115ab115eab414eb819abb844f5c0aa34c0aba3c0c629c0c632c5c08ec5c1abcc235ecc44f5⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified13 : doubleK4RevModes.m7626.check models[12]! input13 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input14 : Chunk := ⟨1,
      wordBlock 24 44 0x29c07529ea8c2ee5193569484e1cac5310ab535706535711598a8c5998ab59d872626a8372911e72e44572e4c87419907468c886a07586a11e86bc6297071197231e9723609732ac988b11a13c45a13c62a14672ab111eab32acab3306ab40abb818d0b83560b84548c0ab19c0d706c0d711c5a075c5d872c5d883cc23a0cc44c8cc5390⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified14 : doubleK4RevModes.m7626.check models[12]! input14 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input15 : Chunk := ⟨0,
      wordBlock 24 29 0x97291a982b6399b4a9a23c85b83963b8991ab9b485b9c4a9c15646c52163c5cc74cc5595cc5d95ce44a9ced2460b5b0312b6461336a960ed1a8501632981952eed1a53016359da74626c858680ce9736a9a13646c0db03⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified15 : doubleK4RevModes.m13296.check models[12]! input15 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix01122.fits (by decide +kernel)

def input16 : Chunk := ⟨0,
      wordBlock 24 41 0x4e02ce53171a5351035354855994a959d5956216a9621aa972a71a72e10372e6467429637466ce86a91a86ac7486b04697291a98859598b90398bb03a14a74a14c74ab1aa9ab3103ab3b63ab4aa9b81595c0a71ac5ac74c5cc74c5d085cc42cecc559529819553016359da74626c858680ce9736a9a13646c0db03⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified16 : doubleK4RevModes.m13404.check models[12]! input16 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011112.fits (by decide +kernel)

def input17 : Chunk := ⟨0,
      wordBlock 24 45 0xd446ce35462935681a4e0cd54e1c1a4e523453068e53115e59d843621c1a621cd5622a19622a34626a197290d572a06372e5057419ab74235e868cd586a0f586bd0597235e988ba398aa3498aba398b42998b505a11c2ca1474eab1115ab115eab3286ab408eb819abb844f5c0aba3c0c632c0d632c5a1a3c5c08ec5c1abc5d843cc235ecc44f5⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified17 : doubleK4RevModes.m9030.check models[12]! input17 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input18 : Chunk := ⟨1,
      wordBlock 24 45 0x2ee5193506623569484e0c8c4e52d05310ab5357065357115998ab59d990621cac626a83626a8c72911e72e4457419907468c8868c6286a07586a11e86bc4586bc6297231e973306988b1198ab1998b5a0a13c45a13c62a14672ab111eab32acab3360ab40abb83560b84548c0ab19c0d706c0d711c5a075c5c0abc5d872cc2360cc44c8cc5390⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified18 : doubleK4RevModes.m9030.check models[12]! input18 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input19 : Chunk := ⟨0,
      wordBlock 24 46 0x29ea432ee50535474e35681a3568434e1c2c4e1cd54e52344e528653074e531115535686598ba35999ab59d843621c1a621cd5622a19622a347290d572a06372e5057419ab74235e86a0f586bd0597068e973286988ba398aa1998aa3498b42998b505a11c1aa11c2ca14629a1474eab1115ab414ec0aa19c0aba3c0c632c5a1a3c5c08ecc235ecc44f5⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified19 : doubleK4RevModes.m7572.check models[12]! input19 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input20 : Chunk := ⟨1,
      wordBlock 24 46 0x2ec4752ee4c82ee5193506623569484e52d05310ab535706598a8c5998ab59d87259d990621cac626a8372911e72a07572e44572e5197419907423a07468c886a07586a11e86bc4586bc629732ac973306988b1198ab1998b5a0a13c45a13c62a14672ab111eab32acab40abb818d0b84548c0ab19c0d706c0d711c5a075c5c0abc5d872c5d883cc5390⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified20 : doubleK4RevModes.m7572.check models[12]! input20 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input21 : Chunk := ⟨0,
      wordBlock 24 38 0x5351035354855994a959d5956216a9621aa972a71a72e1037429637466ce86b90397291a98b90398bb03a14a74a14c74ab1aa9ab3103ab4aa9b81595b83b63c0a71ac0ad1ac5ac74c5cc74c5d085c5dc85cc42cecc5d952981952eed1a53016359da74626c858680ce9736a9a13646c0db03⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified21 : doubleK4RevModes.m13242.check models[12]! input21 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011112.fits (by decide +kernel)

def input22 : Chunk := ⟨0,
      wordBlock 24 19 0x626c8576e91aa13646a93246bb191abb44a9c02b63c046cec0db03cdd27404ed1a095a741236a92901632dec855200ce5b5b0384819596b646⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified22 : doubleK4RevModes.m13188.check models[12]! input22 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix01122.fits (by decide +kernel)

def input23 : Chunk := ⟨0,
      wordBlock 24 21 0xc5a1b5c5c1b5d82b63d8d903d9aa74d9c4a925416b268c4c268d22498a4c4a10de4b0b236e1c956ea2de90a1b592a0de930691930722b5464eb7196bd8ab23⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified23 : doubleK4RevModes.m7068.check models[12]! input23 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix01221.fits (by decide +kernel)

def input24 : Chunk := ⟨0,
      wordBlock 24 33 0x53c6c0559430a6a9910d73210e585c0d732298a9129c1b529ea4c35464e4e0c9553116b598a4c598a91621c957290de72a0de7422de868c4c86a123970722988b2398ab23a1464eab1095ab116bab416bb8196bb845b5c5a1b5c5c04ecc22decc45b5⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified24 : doubleK4RevModes.m6906.check models[12]! input24 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix012111.fits (by decide +kernel)

def input25 : Chunk := ⟨0,
      wordBlock 24 35 0xb84b6bcc5db5d0c1b586bc6cab412bb83585c5c0b5cc52c6298a9129c1b529ea4c2e8c4c2e8d2235064e35464e4e1c9553072253116b535691598a4c598a91621c957290de72a12374196b7422de868c4c86a0de86bd2297069197072298ab23ab416bc0ab23cc45b5⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified25 : doubleK4RevModes.m6852.check models[12]! input25 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix012111.fits (by decide +kernel)

def input26 : Chunk := ⟨0,
      wordBlock 24 26 0x268c6226e91a4a52f44b11156e1cac6e9d156ea26093068e9307119334a9b54672b7195ab7468ed8ab19d8d910d9aa63d9aa74d9c5a900eb03015646023c8526e90349d2466e6485933485b53246⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified26 : doubleK4RevModes.m9240.check models[12]! input26 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix02211.fits (by decide +kernel)

def input27 : Chunk := ⟨0,
      wordBlock 24 28 0xa11d5aab408eb845a9c0c7a9c5d843cc22f4cc45a9cc52f4056d5a0a5ad10a5af410b7a210b7a929808e2eed1a35487253011559da4359db9172a46086806397368697376298a519ab12ac626c85a13646c0db03⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified27 : doubleK4RevModes.m13452.check models[12]! input27 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix02112.fits (by decide +kernel)

def input28 : Chunk := ⟨0,
      wordBlock 24 43 0x3568434e528653068e530762598a63598a8c59d872621cac622af4626acc72911572a06372e50572e5197422f4868d1586a06386bc6286bd05970762973286988b11988b9198ab1998b505a11d5aa13c62a14672ab1115ab3286ab32acab408eb8195ab835a9b845a9c0ab19c0d791c5a063c5c08ec5d843cc22f4cc45a9cc52f4⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified28 : doubleK4RevModes.m9078.check models[12]! input28 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix021111.fits (by decide +kernel)

def input29 : Chunk := ⟨0,
      wordBlock 24 41 0xc9d24635684335695a4e52864e52f4530762531115535686535711598a63598a8c621cac72911572a06372e50572e51974195a868c6286a06386bd0597068e988b9198ab1998b505a13c62a13d62a14672ab1115ab3286ab32acab408eb8195ab845a9c0ab19c0d711c5a063c5c08ec5d843c5d872cc22f4cc52f4⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified29 : doubleK4RevModes.m7620.check models[12]! input29 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix021111.fits (by decide +kernel)

def groups : List ChunkGroup := [⟨doubleK4RevModes.m7794,[input0]⟩,⟨doubleK4RevModes.m7632,[input1]⟩,⟨doubleK4RevModes.m13410,[input2]⟩,⟨doubleK4RevModes.m9036,[input3]⟩,⟨doubleK4RevModes.m7578,[input4]⟩,⟨doubleK4RevModes.m13248,[input5]⟩,⟨doubleK4RevModes.m13194,[input6]⟩,⟨doubleK4RevModes.m13620,[input7]⟩,⟨doubleK4RevModes.m9246,[input8]⟩,⟨doubleK4RevModes.m7788,[input9]⟩,⟨doubleK4RevModes.m13458,[input10]⟩,⟨doubleK4RevModes.m9084,[input11]⟩,⟨doubleK4RevModes.m9084,[input12]⟩,⟨doubleK4RevModes.m7626,[input13]⟩,⟨doubleK4RevModes.m7626,[input14]⟩,⟨doubleK4RevModes.m13296,[input15]⟩,⟨doubleK4RevModes.m13404,[input16]⟩,⟨doubleK4RevModes.m9030,[input17]⟩,⟨doubleK4RevModes.m9030,[input18]⟩,⟨doubleK4RevModes.m7572,[input19]⟩,⟨doubleK4RevModes.m7572,[input20]⟩,⟨doubleK4RevModes.m13242,[input21]⟩,⟨doubleK4RevModes.m13188,[input22]⟩,⟨doubleK4RevModes.m7068,[input23]⟩,⟨doubleK4RevModes.m6906,[input24]⟩,⟨doubleK4RevModes.m6852,[input25]⟩,⟨doubleK4RevModes.m9240,[input26]⟩,⟨doubleK4RevModes.m13452,[input27]⟩,⟨doubleK4RevModes.m9078,[input28]⟩,⟨doubleK4RevModes.m7620,[input29]⟩]

theorem checked : groups.all (fun g => g.check models[12]!) = true := by
  simp [groups,ChunkGroup.check,verified0,verified1,verified2,verified3,verified4,verified5,verified6,verified7,verified8,verified9,verified10,verified11,verified12,verified13,verified14,verified15,verified16,verified17,verified18,verified19,verified20,verified21,verified22,verified23,verified24,verified25,verified26,verified27,verified28,verified29]

theorem span7794 : doubleK4RevModes.m7794.Span models[12]! 0 1 :=
  (ModeRow.Span.leaf input0 verified0)

theorem span7632 : doubleK4RevModes.m7632.Span models[12]! 0 1 :=
  (ModeRow.Span.leaf input1 verified1)

theorem span13410 : doubleK4RevModes.m13410.Span models[12]! 0 1 :=
  (ModeRow.Span.leaf input2 verified2)

theorem span9036 : doubleK4RevModes.m9036.Span models[12]! 0 1 :=
  (ModeRow.Span.leaf input3 verified3)

theorem span7578 : doubleK4RevModes.m7578.Span models[12]! 0 1 :=
  (ModeRow.Span.leaf input4 verified4)

theorem span13248 : doubleK4RevModes.m13248.Span models[12]! 0 1 :=
  (ModeRow.Span.leaf input5 verified5)

theorem span13194 : doubleK4RevModes.m13194.Span models[12]! 0 1 :=
  (ModeRow.Span.leaf input6 verified6)

theorem span13620 : doubleK4RevModes.m13620.Span models[12]! 0 1 :=
  (ModeRow.Span.leaf input7 verified7)

theorem span9246 : doubleK4RevModes.m9246.Span models[12]! 0 1 :=
  (ModeRow.Span.leaf input8 verified8)

theorem span7788 : doubleK4RevModes.m7788.Span models[12]! 0 1 :=
  (ModeRow.Span.leaf input9 verified9)

theorem span13458 : doubleK4RevModes.m13458.Span models[12]! 0 1 :=
  (ModeRow.Span.leaf input10 verified10)

theorem span9084 : doubleK4RevModes.m9084.Span models[12]! 0 2 :=
  ((ModeRow.Span.leaf input11 verified11).append (ModeRow.Span.leaf input12 verified12))

theorem span7626 : doubleK4RevModes.m7626.Span models[12]! 0 2 :=
  ((ModeRow.Span.leaf input13 verified13).append (ModeRow.Span.leaf input14 verified14))

theorem span13296 : doubleK4RevModes.m13296.Span models[12]! 0 1 :=
  (ModeRow.Span.leaf input15 verified15)

theorem span13404 : doubleK4RevModes.m13404.Span models[12]! 0 1 :=
  (ModeRow.Span.leaf input16 verified16)

theorem span9030 : doubleK4RevModes.m9030.Span models[12]! 0 2 :=
  ((ModeRow.Span.leaf input17 verified17).append (ModeRow.Span.leaf input18 verified18))

theorem span7572 : doubleK4RevModes.m7572.Span models[12]! 0 2 :=
  ((ModeRow.Span.leaf input19 verified19).append (ModeRow.Span.leaf input20 verified20))

theorem span13242 : doubleK4RevModes.m13242.Span models[12]! 0 1 :=
  (ModeRow.Span.leaf input21 verified21)

theorem span13188 : doubleK4RevModes.m13188.Span models[12]! 0 1 :=
  (ModeRow.Span.leaf input22 verified22)

theorem span7068 : doubleK4RevModes.m7068.Span models[12]! 0 1 :=
  (ModeRow.Span.leaf input23 verified23)

theorem span6906 : doubleK4RevModes.m6906.Span models[12]! 0 1 :=
  (ModeRow.Span.leaf input24 verified24)

theorem span6852 : doubleK4RevModes.m6852.Span models[12]! 0 1 :=
  (ModeRow.Span.leaf input25 verified25)

theorem span9240 : doubleK4RevModes.m9240.Span models[12]! 0 1 :=
  (ModeRow.Span.leaf input26 verified26)

theorem span13452 : doubleK4RevModes.m13452.Span models[12]! 0 1 :=
  (ModeRow.Span.leaf input27 verified27)

theorem span9078 : doubleK4RevModes.m9078.Span models[12]! 0 1 :=
  (ModeRow.Span.leaf input28 verified28)

theorem span7620 : doubleK4RevModes.m7620.Span models[12]! 0 1 :=
  (ModeRow.Span.leaf input29 verified29)

end Seven.GateBits.doubleK4RevRows0
