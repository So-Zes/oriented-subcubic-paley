module

public import Draft.Core.GatePointBits
public import Draft.Core.GateChunkBits

@[expose] public section

/-! # Single-request tests for the signed exterior colours -/

namespace Seven.GateBits.Sparsebeta1betaPlan294

open GateTable PointBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def codes4806 : Array Nat := (wordBlock 8 60 0xe3000700e3000000e30007a1e36107a1076107a1e36107a107610700e3000000e3000700e3000000e30007a1e36107a1076107a1e36107a1076107 ++
      wordBlock 8 4 0xe30000).toArray
def d4806 : Chart :=
  let commands : Array Action := #[.directed (.high 3) .zero, .directed .zero (.high 3), .directed .zero (.low 4), .directed (.low 1) (.low 5), .empty]
  ⟨[.tip,.tip,.mark,.run,.mark,.run],[2,14,14,49,14,49],(wordBlock 3 60 0x8e08e48e04c84084c84088e48e08e48e04c84084c8408 ++
      wordBlock 3 4 0x8e4).toArray.map (fun i => commands[i]!)⟩

def b4806_0 : List Nat := wordBlock 22 60 0x62dd298b49c5b09e96bd1e5aa7e96a74c59905d6641559703565c0b589a99623f8515b7544ed34478dd11e3344636d118d74405e11015c3ced4cf3b4c3ce294f389e3cd744f2dc73be180ef85f3bd6c8ef5b12ff48cbf7c72a3d2ca8f3d296b14a5ac329605ca58152646389918a2626109898025c814971f025b274969fb25a798967411755fc5d02312d9a44b3bb11c1e8468700cb1fc329d10b06ac2bc4f077fd01d7ea ++
      wordBlock 22 40 0xb13516c47e9b0d322c34c5b0c86ac3217aaab4eaa825992a7e642959896ba625ad98814a62051971d125bf3a9302724b892920cae4807d83b0520e9667a6415e99047a43ede90fa79a8fde6a3877c301df0be77ad91deb62778179de050776c09ddaf4776101dd5926f8e19bde2a
theorem h4806_0 : d4806.checked b4806_0=true := by decide +kernel

def b4806_1 : List Nat := wordBlock 22 60 0xe82d33a0b4be82d2ba0b49e82d23a0b47e82d1ba08b2e62a9f987f9e0037f7fe31dff2177fbf2dcdee372faedcbb0f72dceda3d9b68a0ada163368466d693634e8afd286bb49e3dd275e349d17d2714b48235d2088347cd9d1f3133f509cdcdd3371b8cdc56737125cdc31b3631acd8c333606ccd817b31d2ccc749731522cc546f2e509cb6de72db46cb6a132da51c232cb084a8b75d06dd1e5b5e37ad70d4b54fb6d4e91 ++
      wordBlock 22 40 0xf4c917d2f97f36fcbcd3e8ef3fffbcaa3eaa757aa9ceea91e7aa472ea86ffaa1bdea7c47a9f0fe92e37a4b6ce92dafa4b6ae92da7a4b68e92d9fa4b66e90e0fa4362e90d87a4360e90d7fa435ee90d77a435ce84daba0dfbe837eba0df9e837e3a0df7e837dba0df5e837d3a0b4d
theorem h4806_1 : d4806.checked b4806_1=true := by decide +kernel

def b4806_2 : List Nat := wordBlock 23 60 0x85fc810beeba17dd042f8e885f1c90760520ec09c1d81283b0230760420ec07c1d80e83b00b074ae20e95bc1d2b683a56b074ad20e959c1d2b283a553073ffa0e6a841bfa4837f2906fe4e0dfc941bf91837f2106fe3e0dfc741bcf68379cd06f3960de7241bce38379c506f3860de704141ab826de70345ca0660b40359d8065defec93dfd7d0bf6c787ec8dcfcbc15f962bbec9937d8860fb0625f5f6a3e65dc7cbba4f97439eaf9d3d5730 ++
      wordBlock 23 40 0x934d29269a4e4d34949a691934d21269a3e4d34749a688925699248d0a47f2ac8fba791ebc923c2223f7a4c7e9ed8f4d6d1e90223d0a64799428df2351bcefa32ea8c65aa38cb23717c9fa2f69144ebe389cd0f134d9e2685cc4882e8905a5114052226b343497d868d9f0c0ee2181d542fe44
theorem h4806_2 : d4806.checked b4806_2=true := by decide +kernel

def b4806_3 : List Nat := wordBlock 23 60 0xa2768944ed0e89da1513b41a2768144ecee89af55135e9a26bd144d79e89af35135e5a26bc944d77e85bfad0b299a0590f40a7667cf1acf9e349f31bf3e630e7cb18cf96159f26fb3e4df27a97ccf4aef9daa033b494e767d54ec7a09c2de338465665cd24c3f20986e2d2eef4a5db3acbb3c89762332e5b4e5c8bbcb83cf96f22f2a414e548184a8af79515a928a3b650279ca0245935d3d26ba764d74e49ae9b935d3526ba664d74c49ae92 ++
      wordBlock 23 40 0xad07e757f7beafaf2d5453caa7fc154f45aa9d34547405a8d7f74fc2e69f457d3cbc9a78cdb4d21ee9a18fd33eb8a58a554aff3a95904d2a751a2c06f4580da8b01ad16034a2c0674580ca8b018d16018a2b5934560b68ac1651582ba2b0554560a68ac14515827a2b01d4555b689da3513b45
theorem h4806_3 : d4806.checked b4806_3=true := by decide +kernel

def b4806_4 : List Nat := wordBlock 23 60 0xbf3a697e54aafbfad5f7cacbe72d17ce54ef98af5f3149bc5ac178a012ef9185d8ffebb0fe974c65ee9774dc00aeb7f6a56e0afedbeb15b7ab5b6f00d69b40ed098a5a0db8b3e6ed67b86acf5b7d9e8c1b3b5df676106cabd7d95785b2aa0365535ec766fd8ecdeb1d9bb63b372c766dd8ecdab1d9b363b306c73c1d8e782b1cf03639e02c73bfd8e77eb1cefb639d96bace1574fbaae8a055c27cab83a256dfa2adb48d5b3202b60e45686a1 ++
      wordBlock 23 40 0xcea3399a2b93345706682dacd05ad8e874b1ce3b6399cbc72e3b8c491f1588562a900c41fc18834cb0a34ce13e8fc2334d845be30874f610944c20d2d840f9b042fc6085f7c10bed8217d7042fa6085f3c10be582179b041a5608349c10691820d1f041a3608345c10689820ce2fdbb85fb214
theorem h4806_4 : d4806.checked b4806_4=true := by decide +kernel

def b4806_5 : List Nat := wordBlock 24 60 0x818a2b81876a817f8f817f73817a0480260c8015f87df0537de2ed7d95867d85727b925b7b925a7b8a517b8a507adc7f7acf1979fe3e79ee2a75bb9075ae2a73ae3973a0d3735d6d735d6b735563735561735348734b52734b447345f67345e8734334732ae5731d7f7150337148296f39016f28ed6e32596e22456c34a96c34a26c31fb6c31f46c2f276c271d6c25026c14ee6bfc9f6bfc9e6bef396bef38680abb680aba67faa767faa6675f04675f0267519e ++
      wordBlock 24 40 0x9704d19704d09704cf93fe8493f11e93adac93a5a292749a9267349219ae9219a992099a920995911d2691151c8d86088d7dfe8c75548c65408aeb6a8adb568a72348a6a2a893907893904892ba1892b9e87af1287a1ac8343f5833beb82c0a182b89781b9f281b1e881afd081afcd819fbc819fb9818a47
theorem h4806_5 : d4806.checked b4806_5=true := by decide +kernel

def b4806_6 : List Nat := wordBlock 24 60 0x9bc8459b5f329b57289a4bd29a43c89a260f9a18a999d54899cd3e99a02e999d8098d6bb98c95598c48598b4719744e39744c39744c29744c19744c09744bf9744be9744bd973cd9973cb9973cb8973cb7973cb6973cb5973cb4973cb3973ab3973a9e973a9d973a9c973a9b973a9a973a99973a98972a9f972a8a972a89972a88972a87972a86972a85972a8497126497123b97123a9712399712389712379712369712359704fe9704d59704d49704d39704d2 ++
      wordBlock 24 40 0xa004fc9ffd0e9ffd009ff79a9ff7969ff5049ff4f69ec3e39ec3d49ec3d39ec3d29ec3d19ec3d09ec3cf9ec3ce9eb67d9eb66e9eb66d9eb66c9eb66b9eb66a9eb6699eb6689e60df9e5b839defb99de7af9de5919dd57d9d62459d52319d39e39d2c7d9cb6959ca92f9c65ce9c5dc49c33449c25de9bd859
theorem h4806_6 : d4806.checked b4806_6=true := by decide +kernel

def b4806_7 : List Nat := wordBlock 24 60 0xaa8d46aa8a98a93876a9306ca8ab1ea8ab09a8a855a8a854a8a04ba8a04aa89b0aa89af5a6fb63a6f0aba6a7f5a6a7f4a6a7f3a6a7f2a6a7f1a6a7f0a6a7efa6a7e8a69feba69feaa69fe9a69fe8a69fe7a69fe6a69fe5a69fdea624a2a61c98a5717ea566c6a5260ca518a6a4ee24a4eb7ca4e36ca4de16a4a00ca49d5ea49ad3a492c9a48defa485e5a44ae5a381e5a37c89a36190a35edea35c30a3542aa1d7a6a1ca40a0f15fa0ec03a04dbca04056a00500 ++
      wordBlock 24 40 0xae599fae598eae598dae598cae598bae598aae5989ae5988ae541fae5195ae5184ae5183ae5182ae5181ae5180ae517fae517eacc2b8acbaaeac9d1eac9d02ac8fb8ac8f9cac5453ac4c4aac46edac4440ac1c6fac11b7abce57abcba9abc900abc0f6abbc29abb41faab84faab030aaaad4aaa83baa9a94
theorem h4806_7 : d4806.checked b4806_7=true := by decide +kernel

def b4806_8 : List Nat := wordBlock 24 60 0xb90cc6b9076ab904bfb8e9c1b8e713b78ae8b77ad4b71719b7146bb65bf5b65beeb6593bb65939b6568db6568bb64e8fb64e88b60102b60101b60100b600ffb600feb600fdb600fcb600eeb5f0eeb5f0edb5f0ecb5f0ebb5f0eab5f0e9b5f0e8b5f0dab4fa62b4ea4eb40348b4009ab2f74cb2ef42b2ed20b2dd0cb24186b23420b16d62b16558b0ea0fb0e205b0d9fcafe378afdb6eafd6a0afce96af2af0af2842aed2c5aed2beaec2b1aec2aaaeb7e6ae6185 ++
      wordBlock 24 40 0xbd8a25bd8781bd84d3bd7cd2bd7cd1bd7cd0bd7ccfbd7ccebd7ccdbd7cccbd7cbfbcbe2cbcb0c6bc8399bc7633bc32dabc32bebc2ad0bc2ab4bbed28bb341cbb26b6bb21febb21f0bb11eabb11dcbab0f2baa38cba7905ba7650ba6e4dba68eaba4dc6ba2aedba283fba1b6eba18beba10b4ba0b5ab914d3
theorem h4806_8 : d4806.checked b4806_8=true := by decide +kernel

def b4806_9 : List Nat := wordBlock 24 60 0xc6ee1ac6de06c6bb32c674eac66ce0c56434c56433c56432c56431c56430c5642fc5642ec5642bc56166c5595cc55420c5541fc5541ec5541dc5541cc5541bc5541ac55417c4e0e5c4d0d1c4b5d1c4b323c3ec77c3df11c2ab35c2ab27c29dcfc29dc1c28871c25a5ec25a57c25254c2524dc22523c22275c1d711c1cf07c1a4a5c1973fc0ce43c09e0ac090a4bfbfc3bfafafbf141fbf06b9be3336be2b2cbd8a38bd8a37bd8a36bd8a35bd8a34bd8a33bd8a32 ++
      wordBlock 24 6 0xc7f4b9c7e4a5c7716bc76157c748fac73b94
theorem h4806_9 : d4806.checked b4806_9=true := by decide +kernel

def bad4806 : List Nat := (((b4806_0 ++ b4806_1) ++ (b4806_2 ++ (b4806_3 ++ b4806_4))) ++ ((b4806_5 ++ b4806_6) ++ (b4806_7 ++ (b4806_8 ++ b4806_9))))
theorem ok4806 : d4806.checked bad4806=true :=
  (PointBits.Chart.checked_append _ (PointBits.Chart.checked_append _ (PointBits.Chart.checked_append _ h4806_0 h4806_1) (PointBits.Chart.checked_append _ h4806_2 (PointBits.Chart.checked_append _ h4806_3 h4806_4))) (PointBits.Chart.checked_append _ (PointBits.Chart.checked_append _ h4806_5 h4806_6) (PointBits.Chart.checked_append _ h4806_7 (PointBits.Chart.checked_append _ h4806_8 h4806_9))))

def codes4864 : Array Nat := (wordBlock 8 60 0xa100000000000000a100000000000000a100000000000000a100000000000000a100000000000000a100000000000000a100000000000000 ++
      wordBlock 8 4 0xa1000000).toArray
def d4864 : Chart :=
  let commands : Array Action := #[.empty, .directed .zero (.low 4)]
  ⟨[.tip,.tip,.mark,.mark,.run,.run],[2,14,14,14,49,49],(wordBlock 1 60 0x80808080808080 ++
      wordBlock 1 4 0x8).toArray.map (fun i => commands[i]!)⟩

def b4864_0 : List Nat := wordBlock 24 12 0xc74e95c692fec63e95c5d76cc1b362c07de2bf9369bec510b2e5e1b23d0ab07adab05eb8
theorem h4864_0 : d4864.checked b4864_0=true := by decide +kernel

def bad4864 : List Nat := b4864_0
theorem ok4864 : d4864.checked bad4864=true :=
  h4864_0

def codes4870 : Array Nat := (wordBlock 8 60 0xa100a100a100a100a100a10000000000a100a100a100a100a100a10000000000a100a100a100a100a100a10000000000a100a100a100a100 ++
      wordBlock 8 4 0xa100a100).toArray
def d4870 : Chart :=
  let commands : Array Action := #[.empty, .directed .zero (.low 4)]
  ⟨[.tip,.tip,.mark,.mark,.run,.run],[2,14,14,14,49,49],(wordBlock 1 60 0xaaa0aaa0aaa0aa ++
      wordBlock 1 4 0xa).toArray.map (fun i => commands[i]!)⟩

def b4870_0 : List Nat := wordBlock 24 60 0x93c1b493af7393af6c93af6593af578efe878efe728ec6e98ec6e28e3a2e8d20c78d20b28c777d8c776f8c775a8c7753872784872776870bf7870be9870bc4870bbd8552f48552e6836b317fdd817fdd577f7fe87f7fbe7f50cb7f50bd7e37557e08be7e08a97e08a27e089b77c4ca77c4c37796137795f777956c77956576da8276da7b741b0c7013667013516fdae76fdacb6fda7a6fda6c6fbe6a6fbe556c724e6899e16899cc689019689012687df5687dd2 ++
      wordBlock 24 40 0xabe70daaf312aaf2efaadfdaaa5d23aa5c8ca9d93ea8d2a2a84f54a7cc06a7494fa748b8a5becea53c17a42be1a42b81a324e5a2aba8a2ab7ea2a1f7a21ea9a19b5ba1180da011719f8e239f0ad59f0a759e03d99c96c59c96b09b7ccf9b7cc19af08a9af083969dc7969da4968149968134944e7293c1d7
theorem h4870_0 : d4870.checked b4870_0=true := by decide +kernel

def b4870_1 : List Nat := wordBlock 24 35 0xc769ffc73b3dc71f75c71f60c5b153c42769c29d7fc1aa1ec196d7c196d0c18e10be7a3cbbe9b6bb6668ba5662ba5632b9d2e4b94fc6b7c5dcb7a91db7a908b7428eb63bf2b53556b4b208b42ebab42e8ab3ab3cb2d383b2ae3eb2ae1bb29b36b00ab0ae80c6ad7a2a
theorem h4870_1 : d4870.checked b4870_1=true := by decide +kernel

def bad4870 : List Nat := (b4870_0 ++ b4870_1)
theorem ok4870 : d4870.checked bad4870=true :=
  (PointBits.Chart.checked_append _ h4870_0 h4870_1)

def codes4872 : Array Nat := (wordBlock 8 60 0xa1000000a100a1000000000000000000a1000000a100a1000000000000000000a1000000a100a1000000000000000000a1000000a100a100 ++
      wordBlock 8 4 0x0).toArray
def d4872 : Chart :=
  let commands : Array Action := #[.empty, .directed .zero (.low 4)]
  ⟨[.tip,.tip,.mark,.mark,.run,.run],[2,14,14,14,49,49],(wordBlock 1 60 0x8a008a008a008a ++
      wordBlock 1 4 0x0).toArray.map (fun i => commands[i]!)⟩

def b4872_0 : List Nat := wordBlock 24 60 0xb31e84b2b6f8b204c9b1949ab01443b000edae80c6ac738eabf039ab764baadfdaa95687a8d2a2a7cc06a65554a6553fa65538a65531a5becea4b8bda3a833a34afaa2a1f7a19b5ba1180da011719e91389e912a9e91159e910e9d9d379cfd989c79e89bfffa9b8fce9af9f198dd6997d9de975815826e0d826e06826dff826df8826df1826dea826de3737ba3737b9c737b95737b8e737b87737b80737b796dcd576dcd506dcd496dcd426dcd3b6dcd346dcd2d ++
      wordBlock 24 30 0xc8c527c841d9c82618c73271c60fb3c59f24c582d2c29d7fc21a31c17b1ac10ac2c00cf4c00426bf7745be5d83be5487bbe9b6bae31ab9e543b8afc0b848fab7c5dcb7428eb59becb59be5b59bdeb59bd0b53556b4b208b33177
theorem h4872_0 : d4872.checked b4872_0=true := by decide +kernel

def bad4872 : List Nat := b4872_0
theorem ok4872 : d4872.checked bad4872=true :=
  h4872_0

def codes4888 : Array Nat := (wordBlock 8 60 0xe30000a1000000a1e3a1000000000000e30000a1000000a1e3a1000000000000e30000a1000000a1e3a1000000000000e30000a1000000a1e3a100 ++
      wordBlock 8 4 0x0).toArray
def d4888 : Chart :=
  let commands : Array Action := #[.empty, .directed .zero (.low 4), .directed (.low 1) (.low 5)]
  ⟨[.tip,.tip,.mark,.mark,.run,.run],[2,14,14,14,49,49],(wordBlock 2 60 0x204064002040640020406400204064 ++
      wordBlock 2 4 0x0).toArray.map (fun i => commands[i]!)⟩

def b4888_0 : List Nat := wordBlock 24 60 0xc30e70bcca3ab9d2d5b5a3f8b59befb59beeb4b1c9b41be3acedb1abe702a73f65a65945a65544a65540a5bf5aa324f8a011249f26ff9e97cc9e911b9e911998e2c397f8ae9762d09033f6899c58836b32836b317c2a17741b10741b0c6c72506c724e5dc5045dc3ad5dbd8d5dbc3656ad7e56a6cb567eca567c1c4f7f334f788048466448425f482aa348254741046141030a39e9ce39e5c932c60732bf5432bb8332b77e32a7cb32a674326a29325706324d71
theorem h4888_0 : d4888.checked b4888_0=true := by decide +kernel

def bad4888 : List Nat := b4888_0
theorem ok4888 : d4888.checked bad4888=true :=
  h4888_0

def codes4890 : Array Nat := (wordBlock 8 60 0xa100a100a1000000a100000000000000a100a100a1000000a100000000000000a100a100a1000000a100000000000000a100a100a1000000 ++
      wordBlock 8 4 0xa1000000).toArray
def d4890 : Chart :=
  let commands : Array Action := #[.empty, .directed .zero (.low 4)]
  ⟨[.tip,.tip,.mark,.mark,.run,.run],[2,14,14,14,49,49],(wordBlock 1 60 0xa880a880a880a8 ++
      wordBlock 1 4 0x8).toArray.map (fun i => commands[i]!)⟩

def b4890_0 : List Nat := wordBlock 24 60 0xbed7afbed772bec510bea921bb499dbaa81bba8517ba6892b94faeb835d6b7e1ffb7a927b78d03b2e5e1b2ae2eb23d0ab2217fb10821b10775b0b3b4b0687ab05eb8ad83c3ab0ebfaaf302aacbc0aa9569aa6653a9d932a94cf5a93a2fa4894ba4844ba45198a3c4e9a2da3da2ab8ba21ea3a1eff59dcbeb9daf669d5b009d234d9c969e9c966c9c38d39c09bd9b7d409b7caa9af05f9aeffb98e32897f8dd97623c944e668e3a1685f1de7e374f77090b718106 ++
      wordBlock 24 15 0xc7ac34c7ac2ec74e95c71f7fc6c1b4c63e95c60621c5e999c5d76cc3f8c3c1b362c196ddc099a0bf9369bf6421
theorem h4890_0 : d4890.checked b4890_0=true := by decide +kernel

def bad4890 : List Nat := b4890_0
theorem ok4890 : d4890.checked bad4890=true :=
  h4890_0

end Seven.GateBits.Sparsebeta1betaPlan294
