module

public import Draft.Core.GatePointBits
public import Draft.Core.GateChunkBits

@[expose] public section

/-! # Single-request tests for the signed exterior colours -/

namespace Seven.GateBits.Sparsebeta1betaPlan149

open GateTable PointBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def codes2808 : Array Nat := (wordBlock 8 60 0x81098109810081008100810081098109810981098100810081008100c1e38165c1e381658100810081008100c1e38165c1e381658100810081008100 ++
      wordBlock 8 4 0x81098109).toArray
def d2808 : Chart :=
  let commands : Array Action := #[.empty, .directed .zero (.low 3), .directed (.high 2) (.low 2), .directed (.low 1) (.low 5), .directed .zero (.low 4), .directed (.low 3) .zero]
  ⟨[.tip,.tip,.run,.mark,.run,.mark],[2,14,49,14,49,14],(wordBlock 3 60 0x34d20820834d34d2082088ca8ca2082088ca8ca208208 ++
      wordBlock 3 4 0x34d).toArray.map (fun i => commands[i]!)⟩

def b2808_0 : List Nat := wordBlock 22 60 0xb0ca42c3284a19c528670ea1963286586a0703a81a869c55ce713eb9839d260e6a98384a60e08968ad65a25383cd820f17679d1cde74116f44a9bd0c86714759c510670ccd9c3265f559d7d4a35d18bd7462a5d1735745c85ac08d6afc14b71212dac0420ead0834925e38c9781f21318084b3a1ae0446b6271866946187f10e9444386710d2e8433320fa5383e8ec089c80226be0894702245804955c124f504787811cf8 ++
      wordBlock 22 40 0xecb60fb2d7eecb487b2d1ce20d8b8829eddfcb777da5d9f88f67c39d9e24767709d9d103673ded5d987575ffd1c09f46e9fd1abdf46a95d1a3cb4682ecda4a7368c7cd8e5f362d3cd87d3360cec13a1704dc1be555ef93cfb580ded602db57dced5f69b4ead2d39f0b0cedac33aa
theorem h2808_0 : d2808.checked b2808_0=true := by decide +kernel

def b2808_1 : List Nat := wordBlock 23 60 0x927ec724f76e48cecc918518dcd7f1b997636ff2c6df218c44e318883e2eca8c5d88d8b2097163fa629010c51efb8a3d331478de26d5ac4daa889b1971362fa1e608c3cb4d85d6070babe61751fc2ea3584b78f096d9610892c20f9d838b77071565fef32bfdcdd7f70fcfee071f58ef3eb17c7be3c0f7c161ee59c3dca747b4db4f69549e52533ca444794074f27ac9e3bf63c76c6777974eeefd9ddd683bba6e773280ee64d9dcc6f3b98d4 ++
      wordBlock 23 40 0xa6f63d4affca95f97522b0ba4530746d8ba8dae651478ba28d8f448822890a250b8aba1709342df9e85b91d093eba12403406c2a80d7f5019e4a033b13bd9fa77a7b4e86b69d099938ebbe71cb3cd76349aeba5300d8a600ed4adc1495b51929abca522fd4a447293eb9127d59a4af7ac95e31
theorem h2808_1 : d2808.checked b2808_1=true := by decide +kernel

def b2808_2 : List Nat := wordBlock 23 60 0xd3b7eba0fd533f76a67eecacf92a38dcc4f1b8f6e34c07c6974b8b6dfb16d8e626c22c48ae189143b10ff3621f84c3278b86476f0b3bfe166bbc0cdb981955300958e0124fbf8f497f1d0af3f65de7e69ba5aff74afded8b95db16c9b5e99d6bd02ad4222da8381b428f368505ecf71bd9ed73b3915b671fa6c2826584f88b00c6b5eedfebdd5dd7706baedf4f5d253aba414553ed6aa7a9d50e0eaa1b595435d3a86a1f4df2b29be53537b24 ++
      wordBlock 23 40 0xf2145fe42737c1c43f6fe22edfc39dbf0e3b7e19764b5ce7d251cfa31b9de3c73bb52e6f131cde24f9bc1b737831e5084bc9ab47934d5f164ffe2c9ebc58acf8b154f10a45ddef2bb2e49365c306c8e35d91c5fb2343f64684ec432fd88413ad578b5aaee6b0adcd5ba45a9322b50220e9dc01
theorem h2808_2 : d2808.checked b2808_2=true := by decide +kernel

def b2808_3 : List Nat := wordBlock 24 60 0x97ceb997ceb697cdf597cdf297a3cd97a3c797a2a797a2a1975fec975fe7975f8a975f8596a23696a110952e56952c6c93b73293b54890a23890a1d690a075909fb18f73f48f72ce8e1e0b8e1bbf8c3a9b8c3975894cae894bea89474589461f8845b08845ab88448a884485880ef287059a85323b85317784a7e08243ed8243ea824329824326821e6a821da681d52581d4c3807d19807acd7fc1877fbf3b7e2c657e2a7b7aa6dc7aa67a7a9fb77a9e91796764 ++
      wordBlock 24 40 0xa211caa155fca1559aa13b649efec09efe5e9eacee9eac2a9e8e309e8dce9e44b49e438e9e37a49e27909e16d49e16109d80699d7f439d10439d0f7f9cf1839cf1219c11f49c10ce9beae39bea819bc3a29bc2de9abd079abc439a02399a01d799ddab99dd499965f79964d198afce98af0a985f5b985e35
theorem h2808_3 : d2808.checked b2808_3=true := by decide +kernel

def b2808_4 : List Nat := wordBlock 24 60 0xade8fdad3402ad333eacec3aaceb14aceab2acea50ace387ace261acc654acc46aac841aac2d04ac2cffac2bdeac2bd9abb7c9abb705abab34ab2a0dab28e7aab91faab735aa6e7eaa6d58a91989a918c5a88f2ca70fa3a70e7da67989a67863a62b41a62a7da605bea604faa595f6a59594a590f2a5838ca572f9a571d3a54d68a54c42a51f9aa51ed6a46468a4621ca43e88a43dc4a41fc4a41f62a34e14a31265a311a1a2c758a2c694a213baa213b4a211d0 ++
      wordBlock 24 40 0xb93151b7502db74f07b72bcfb72b6db6bb4db6baebb62538b624d6b5ffaeb5ff4cb45cddb45bb7b437bdb436f9b4306ab42860b411d7b410b1b3f280b3f21eb3a76cb3a70ab35b48b35a22b3248ab2d984b2abcab21b32b20557b2030bb1d2ddb0fe59b0fd95b09e8aafbd7cafbd72aef6f3aef691adea23
theorem h2808_4 : d2808.checked b2808_4=true := by decide +kernel

def b2808_5 : List Nat := wordBlock 24 60 0xc6f9b7c6f8f3c5fb04c5f91ac598bec522c5c4f342c4f2e0c3ee2ec3ed08c3433cc2e60ac2e5a8c2e510c2e4aec2e44cc2e388c298e2c297bcc26e5fc26d39c23ca0c1b7cac1b6a4c1360cc1084cc00731c00725bfaaf4bfaa30becccabecae0be6a84be1a04bdf481bd9e80bd9e1ebd63ddbc9a6bbc9945bbb7d0bbb76ebb9084bb8fc0bb8b79bb8b17bb8ab5bb89f1bb56a5baf5cbbaf37fba52c4ba3974ba384eb9610eb95fe8b9496cb933a7b9339db9315b ++
      wordBlock 24 7 0xc8af56c8af50c7a5fec7902fc78de3c75db5c73575
theorem h2808_5 : d2808.checked b2808_5=true := by decide +kernel

def bad2808 : List Nat := ((b2808_0 ++ (b2808_1 ++ b2808_2)) ++ (b2808_3 ++ (b2808_4 ++ b2808_5)))
theorem ok2808 : d2808.checked bad2808=true :=
  (PointBits.Chart.checked_append _ (PointBits.Chart.checked_append _ h2808_0 (PointBits.Chart.checked_append _ h2808_1 h2808_2)) (PointBits.Chart.checked_append _ h2808_3 (PointBits.Chart.checked_append _ h2808_4 h2808_5)))

def codes2924 : Array Nat := (wordBlock 8 60 0xc3c32d65c3c32d65c3c32d65c3c32d65c3000000c3000000c3000000c3000000 ++
      wordBlock 8 4 0x0).toArray
def d2924 : Chart :=
  let commands : Array Action := #[.empty, .directed (.low 1) (.low 4), .directed (.high 2) (.low 2), .directed (.low 4) (.low 1)]
  ⟨[.tip,.tip,.run,.run,.mark,.mark],[2,14,49,49,14,14],(wordBlock 2 60 0x5e5e5e5e40404040 ++
      wordBlock 2 4 0x0).toArray.map (fun i => commands[i]!)⟩

def b2924_0 : List Nat := wordBlock 24 60 0x86e4aa86595284b8db84ae23809e53809c0780976f808bf37f65fc7f60a07e24ee7e211a7e20567e159e79e3c579dce179dc1d79db5979da9579d9d179d90d79d8497837a07832447583a9728a92727a7e6fceb16fcadd6fca196fc9556fc8916fc7cd6fc7096fc6456d8be16b83f66b81aa6b7d126b71966a3d236a262b6a20cf6a200b6898a6689596688ade6889565faf4e5ab09c4fe1a0497ff34113203a2f2e2cc69f2bd253263d082459cc1a1047166f5a ++
      wordBlock 24 40 0xa34ce4a34ca8a34788a3474ca171d4a1671ca14f1a9da02e9d901a9c1ef59c19999a43a99a38f196972396959b96889796870f95781795611f955bc3955aff931538930a808f43ae8f339a8e25048e10588e0d488e07ec8bc4788bc1688bb6b08bb52886f7ce86f70a86f64686f58286f4be86f3fa86f336
theorem h2924_0 : d2924.checked b2924_0=true := by decide +kernel

def b2924_1 : List Nat := wordBlock 24 60 0xbec55fbec49bbec3d7bec313bc88afba80c4ba7e78ba79e0ba6e64ba58aeba5890ba489aba487cb95f25b8d7f5b8d299b79734b79360b7929cb787e4b355b0b34eccb34e08b34d44b34c80b34bbcb34af8b34a34b2316bb21a73b21517b21453b1f456b1f447b1eefab1eeebaef594abfc7dabec69abacb3aade58aac9acaac69caac140a938fba935eba92b33a929aba89f87a89f78a894cfa894c0a4f3fea4f276a4e572a4e3eaa3af0ea39816a392baa391f6 ++
      wordBlock 24 29 0xc79823c7975fc7969bc795d7c79513c7944fc7938bc784ffc6f9a7c5eed4c5eeb6c5e41cc5e3fec536bec533aec528f6c5276ec1ac94c1ac67c19c80c19c53c13ea8c13c5cc137c4c12c48becb7fbec7abbec6e7bec623
theorem h2924_1 : d2924.checked b2924_1=true := by decide +kernel

def bad2924 : List Nat := (b2924_0 ++ b2924_1)
theorem ok2924 : d2924.checked bad2924=true :=
  (PointBits.Chart.checked_append _ h2924_0 h2924_1)

end Seven.GateBits.Sparsebeta1betaPlan149
