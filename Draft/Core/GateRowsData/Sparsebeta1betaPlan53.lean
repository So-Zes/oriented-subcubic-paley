module

public import Draft.Core.GatePointBits
public import Draft.Core.GateChunkBits

@[expose] public section

/-! # Single-request tests for the signed exterior colours -/

namespace Seven.GateBits.Sparsebeta1betaPlan53

open GateTable PointBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def codes928 : Array Nat := (wordBlock 8 60 0xb00e30000000000000000000000e300000000000000000000000000000000000b00e30000000000000000000000e3000000000000000000000000 ++
      wordBlock 8 60 0xba1e3a10b0000a10000000000000000000000000b0000000b00e3000b0000000ba1e3a10b0000a10000000000000000000000000b00000000 ++
      wordBlock 8 8 0xb00e3000b).toArray
def d928 : Chart :=
  let commands : Array Action := #[.empty, .directed (.low 1) (.low 6), .directed (.high 5) .zero, .directed .zero (.high 5)]
  ⟨[.tip,.tip,.mark,.mark,.mark,.run,.mark],[2,14,14,14,14,49,14],(wordBlock 2 60 0x210000010000000021000001000000 ++
      wordBlock 2 60 0x2de0c000002021202de0c00000200 ++
      wordBlock 2 8 0x212).toArray.map (fun i => commands[i]!)⟩

def b928_0 : List Nat := wordBlock 26 60 0x26ef7c084d8b6212ccc8841d2220fde787eb0ac1f900807dcf941f57c207c58ce1cabde07074ac1bc165061b319177b4e451d8e71450b5c50f7cf14186fc4797f511b7184466bd511883343f3c6b0c4b03c30e1070bed39c2f69df0936fec23fae308cfd3c2319cb080b0fc09f28102733f409a77902571c40936ed02445a408ebe5021ed64086b45017ff80058f54015a74005444c0147b2004d3c0012e3d004ae3c01222e004114b00f190c0355b700cc0cc02e52b00a688c02749f0099ce4024f1b ++
      wordBlock 26 40 0xac5b9423e8a6388743fe1923aa81457f5e85e3777550d5cba40471a6591aeeada5f4097566b9b351f2b59475a4a51ba6f94679324ab14d110acc243fc4b90f80a243cd668edee1d3b43414ec51713b0afb4d2cf0833bfd00cd18b3328a960ca2993328a4d0c685d8308411cc13f482eab948b3ed902aead14aafd212989c749d9f89
theorem h928_0 : d928.checked b928_0=true := by decide +kernel

def b928_1 : List Nat := wordBlock 26 2 0xc1e6366eae0c7
theorem h928_1 : d928.checked b928_1=true := by decide +kernel

def bad928 : List Nat := (b928_0 ++ b928_1)
theorem ok928 : d928.checked bad928=true :=
  (PointBits.Chart.checked_append _ h928_0 h928_1)

def codes930 : Array Nat := (wordBlock 8 60 0xe300000000000000000000a1e30000a1e3000000e3000000e3000000e3000000e300000000000000000000a1e30000a1e3000000e3000000e3 ++
      wordBlock 8 60 0xe3000000000000000000000000a1000000000b0000000b0000000b00e3000b00e3000000000000000000000000a1000000000b0000000b000000e3 ++
      wordBlock 8 8 0xb00e3000b).toArray
def d930 : Chart :=
  let commands : Array Action := #[.directed (.low 1) (.low 6), .empty, .directed .zero (.high 5), .directed (.high 5) .zero]
  ⟨[.tip,.tip,.mark,.mark,.mark,.run,.mark],[2,14,14,14,14,49,14],(wordBlock 2 60 0x545555585854545454555558585454 ++
      wordBlock 2 60 0x455555595757574745555559575754 ++
      wordBlock 2 8 0x5747).toArray.map (fun i => commands[i]!)⟩

def b930_0 : List Nat := wordBlock 25 60 0x3b18931d83180eae5907572ac38f9be9b76ed8db9ca068700e31169b9806c14bef9ce5538df2995d413663cc93026248eb79246f0991e9d108f49184356db216091909b21484d8ee4194ad20920f10370847d52c23e9bfb1c3f858c95d985d118e2c8647161d0a0b0a80051a35c28b5b6144352093ae9049c74c22397710f6a20870c7c4385ea1feac40fed5806f50a837a6cc1b52820d6fee86706543380de18f3860c6947856b9a42b5c0e152ae50a6c718029ad400a9cc003405 ++
      wordBlock 25 40 0xa688d653446428fe0b72b103e8cbc03465dfe2207866f87b917c3db3bb4ca11a4bcf2ce43a7661bcab18521580c718bde4fe5ee5192cf2c715f4d70af83e1541625a951c954663baa321c94ead50a5487b529b87e8c9ca2455aab22208d1050ba482610c412c81204bb5d0212a4809edd3f5f9e9fae750f872c87c315a
theorem h930_0 : d930.checked b930_0=true := by decide +kernel

def b930_1 : List Nat := wordBlock 26 17 0x256ffee8fdf4ce33f81988b15ce1923a08183089fc42507a54b8ddd5429732641dc6995e6bf82719327dc64c9e1d9326dd5f661c566df38
theorem h930_1 : d930.checked b930_1=true := by decide +kernel

def bad930 : List Nat := (b930_0 ++ b930_1)
theorem ok930 : d930.checked bad930=true :=
  (PointBits.Chart.checked_append _ h930_0 h930_1)

def codes936 : Array Nat := (wordBlock 8 60 0xe3000b0000a1650000a16500e3000b00e3000b0000a1650000a16500e300e300e300e30000a1e30000a1e300e300e300e300e30000a1e30000a1e3 ++
      wordBlock 8 4 0xe3000b).toArray
def d936 : Chart :=
  let commands : Array Action := #[.directed (.low 1) (.low 5), .directed .zero (.high 4), .empty, .directed (.high 2) (.low 2), .directed (.high 4) .zero]
  ⟨[.tip,.tip,.run,.mark,.run,.mark],[2,14,49,14,49,14],(wordBlock 3 60 0x41448b48b41441448b48b410410488488410410488488 ++
      wordBlock 3 4 0x414).toArray.map (fun i => commands[i]!)⟩

def b936_0 : List Nat := wordBlock 22 60 0x787909df8be774ce9ca9cc701d8dc07556fb8e1ba3306e2191b7dac6debe1b78506db661b58286cca91b0d206b9e71ac2186637a58da64634a4968f2359a67d6441b587a5d5f91357b0515d38f571a415ae0b55255d471db4f6f2d36b3f4d16ed320374beacd2d52f4abead28a27473a4d1a468469108fc15b3e6f5cddacb363f0ccf60c33d7c8c89272fcc5cb828b2cc578a30e7282d8c9e5df27016c99ad725d54c94fcf ++
      wordBlock 22 40 0xacda2eb1359ac37f6b033babe236af331aba1e6ac2f5aa75c6a77eda949a6a2ce5a6f1669af0fa625a67af219e267672f2e9cbc124e4c792fd0e49b4d9266fe4743b913ade42ac190a4ce403af8e295a335a58cd58225b2082701a076827dbf99f24de7ad149e8ece79a529e43c6
theorem h936_0 : d936.checked b936_0=true := by decide +kernel

def b936_1 : List Nat := wordBlock 24 38 0x9683309683098e02e98e02d57e08e37e08c2395fcc38340c37078635dc9334b06933838732026d31a1f83191f2310be830dd7230dd56309b5c2f24342efeb02ed92c2eb6562eb3a82eae472ea8f02ea6422e8e242e68a02e431c2c17a32bf21f2bcc9b2bc5582ba7172b81932b7a502b5c0f
theorem h936_1 : d936.checked b936_1=true := by decide +kernel

def bad936 : List Nat := (b936_0 ++ b936_1)
theorem ok936 : d936.checked bad936=true :=
  (PointBits.Chart.checked_append _ h936_0 h936_1)

def codes946 : Array Nat := (wordBlock 8 60 0x8700000000000000870000000000000087000000000000000000000000000000000000000000000000000000000000000000000000 ++
      wordBlock 8 4 0x87).toArray
def d946 : Chart :=
  let commands : Array Action := #[.empty, .directed (.high 3) (.low 3)]
  ⟨[.tip,.tip,.mark,.run,.run,.mark],[2,14,14,49,49,14],(wordBlock 1 60 0x10101000000000 ++
      wordBlock 1 4 0x1).toArray.map (fun i => commands[i]!)⟩

def b946_0 : List Nat := wordBlock 22 6 0xbe591a8ce3987abf1baeab52329cde831
theorem h946_0 : d946.checked b946_0=true := by decide +kernel

def bad946 : List Nat := b946_0
theorem ok946 : d946.checked bad946=true :=
  h946_0

def codes948 : Array Nat := (wordBlock 8 60 0xe3006900e3006900e3006900e3006900e3006900e3006900e30069000000e3000000e3000000e3000000e3000000e3000000e3000000e3000000e3 ++
      wordBlock 8 4 0xe30069).toArray
def d948 : Chart :=
  let commands : Array Action := #[.directed (.low 1) (.low 5), .empty, .directed (.low 3) (.high 3)]
  ⟨[.tip,.tip,.mark,.run,.run,.mark],[2,14,14,49,49,14],(wordBlock 2 60 0x464646464646465454545454545454 ++
      wordBlock 2 4 0x46).toArray.map (fun i => commands[i]!)⟩

def b948_0 : List Nat := wordBlock 23 30 0x31bb68de55c5b568955e81da8f078ccb3a394463b0fa2cdd8fd62d0e2c4e84ca86782d0cf02a086964002b27c3614f86bf98945525cb444b967c90771900a111fa39c3f472c6a5d08d4b9c163eca2849104154a882a90
theorem h948_0 : d948.checked b948_0=true := by decide +kernel

def bad948 : List Nat := b948_0
theorem ok948 : d948.checked bad948=true :=
  h948_0

def codes954 : Array Nat := (wordBlock 8 60 0xe3a10b0000000b00e3a10b0000000b00e3a10b0000000b00e3a10b00e300000000000000e300000000000000e300000000000000e3000000000000 ++
      wordBlock 8 4 0xb).toArray
def d954 : Chart :=
  let commands : Array Action := #[.empty, .directed (.low 1) (.low 5), .directed (.high 4) .zero, .directed .zero (.high 4)]
  ⟨[.tip,.tip,.mark,.run,.run,.mark],[2,14,14,49,49,14],(wordBlock 2 60 0x1e021e021e021e1000100010001000 ++
      wordBlock 2 4 0x2).toArray.map (fun i => commands[i]!)⟩

def b954_0 : List Nat := wordBlock 22 60 0x668bdd9a04966766d99aed6660fd99591664b8d8b4e05cabd9517ff544a8d50ff554351d48ca750458d40eb550301d40959501aad403fd50053d302bd475a75178d33fdbccff1973fbba4fec3b3bc15ceeafb3ba134ee59f3993fcde83131791cc58eb3158f4c538f2f769cbdaf92f612cbd59d2f4bbcbd0412f364cb57ab2737049c8652716dc9c3092529cc945172509a493fbb24dec48c7251cf4ec37cdc0b31fc20173 ++
      wordBlock 22 40 0x9f16c67c3039f01567bda79eebe67b84b9b38265c76d8bc6622eeea8bb0f22e43289b92a1eafc8391820e1b2837c120dc568366a20d6fa835131fddc47f6c59fd8687f4179f92bc7d69d9dd08c773779dcb30770c99cc9f06f5869bd36c6f42f9bce106f2d89bc8b46f1819a3eca
theorem h954_0 : d954.checked b954_0=true := by decide +kernel

def b954_1 : List Nat := wordBlock 24 41 0x81c167732df46c1e0c61719c60d6545f5b1f5a2e4759a81a58f7b04ba7a44a9b4349d01d35bdf2351d8a344d4d30e664306dce306b203068723065c4306316306068305dba2f1b632f18b52f16072f13592f10ab2f0dfd2f0b4f2e55de2dd2902aedd52aeb272ae8792ae5cb2ae31d2ae06f2addc12857f327c85f
theorem h954_1 : d954.checked b954_1=true := by decide +kernel

def bad954 : List Nat := (b954_0 ++ b954_1)
theorem ok954 : d954.checked bad954=true :=
  (PointBits.Chart.checked_append _ h954_0 h954_1)

def codes980 : Array Nat := (wordBlock 8 60 0x650000006500000065000000c1000000c1000000c1000000c100000000000000000000000000000000000000c1000000c1000000c1000000c100 ++
      wordBlock 8 4 0x6500).toArray
def d980 : Chart :=
  let commands : Array Action := #[.empty, .directed .zero (.low 4), .directed (.high 2) (.low 2)]
  ⟨[.tip,.tip,.run,.run,.mark,.mark],[2,14,49,49,14,14],(wordBlock 2 60 0x80808040404040000000004040404 ++
      wordBlock 2 4 0x8).toArray.map (fun i => commands[i]!)⟩

def b980_0 : List Nat := wordBlock 24 18 0x9666cc9570ec930a988f43758dccc28bbbe087c49687bf4784b32980a6677f60827d7a21784758763bc87626627294f2718ef2718446
theorem h980_0 : d980.checked b980_0=true := by decide +kernel

def bad980 : List Nat := b980_0
theorem ok980 : d980.checked bad980=true :=
  h980_0

def codes985 : Array Nat := (wordBlock 8 60 0xb0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 ++
      wordBlock 8 60 0xba10000000000c300 ++
      wordBlock 8 8 0x0).toArray
def d985 : Chart :=
  let commands : Array Action := #[.empty, .directed (.low 5) .zero, .directed (.low 1) (.low 6), .directed .zero (.low 5)]
  ⟨[.tip,.tip,.mark,.mark,.mark,.mark,.mark],[2,14,14,14,14,14,14],(wordBlock 2 60 0x400000000000000000000000 ++
      wordBlock 2 60 0x1c008 ++
      wordBlock 2 8 0x0).toArray.map (fun i => commands[i]!)⟩

def b985_0 : List Nat := wordBlock 24 15 0xdffb8fd60e62c64e7fb0bc74b0bc57b0bc4ca8bc40a0667f90060c3719ea30a73d1fa76c06738d0549e104b22c
theorem h985_0 : d985.checked b985_0=true := by decide +kernel

def bad985 : List Nat := b985_0
theorem ok985 : d985.checked bad985=true :=
  h985_0

def codes986 : Array Nat := (wordBlock 8 60 0xe3000000e3000000e30000e3e30000e3e3000000e3000000e300000000e3000000e3c165c1e3c165c1e3c1000000c1000000c100c100c100c100 ++
      wordBlock 8 60 0xe3004765e300476500000d0000000d000000c1000000c1000000c1650000c1650000c1650000c165c100c147c100c1470000e300 ++
      wordBlock 8 8 0x0).toArray
def d986 : Chart :=
  let commands : Array Action := #[.empty, .directed .zero (.low 5), .directed (.low 1) (.low 6), .directed (.high 2) (.low 2), .directed (.low 2) (.high 2), .directed (.low 5) .zero]
  ⟨[.tip,.tip,.run,.mark,.mark,.mark,.mark],[2,14,49,14,14,14,14],(wordBlock 3 60 0x100100100900900100100020022ca2ca200200208208 ++
      wordBlock 3 60 0x42342302802800800800b00b00b00b20c20c010 ++
      wordBlock 3 8 0x0).toArray.map (fun i => commands[i]!)⟩

def b986_0 : List Nat := wordBlock 25 60 0x4b26c2a5932dd23ee76859c6742abc62155af909877884bff541cc31a0e5870f7a98c7b434d3da0831dcf9dcee78606851d33408489a01e9cd00db25f20562f8f641782408bc0d7656c48f2512c39288fe48a07a444bdf3225dd99099ce884c55841d07120e7719007ff87b97363dca0d174a5c8b5b4e45ad8e4251823128bae09368c0492c4c24949811b49c08d9be042269a21128609ac7684ae09424ecb612734605de4882e46c416962e0b498904108e01f77600fba2205de4c ++
      wordBlock 25 40 0xd1137ce8898d74444c3a21dc9cfe5e2e7f2dff3f93479f32b7ce981be73141f38082f9b98e7cbf96465dc8a32eb97196dc18c3a0bcd7d6a7a9b9eb342b4279415934519bae16e42ceee394763b2f2f8d7997c65a2b7a2395bd0b92cd3ca9662db8b305cc59821f2b60d65442742a20fd34c6c84262e19d3121d6988dd6
theorem h986_0 : d986.checked b986_0=true := by decide +kernel

def b986_1 : List Nat := wordBlock 26 60 0x76e6459d8cbcc762ae21d8a6fa76296e1d738f7751d61dd1f585729de29c9e24672785d9c9df3672779f9c9ddae7277141c9da9e722c631c607aa7174689c5cf627173bc9c53ddf70b06b1bf3bee6fc40f1bedf4a6fb76f1bd8f2e6f30ad1bca2da6f20991bbd6de6ee5a51bb56446e5d2f9b7070e6d56939adbe7f6b6f9e5adbcf16b6ea95adb6d16b49f75ad27b36b48cddabf5c16a44b01a884d96a21351a881c46a1f4b1a87ae069d5e71a7574869d4eb1a54d7969434a5a38b4968d2be5a226fc ++
      wordBlock 26 40 0x848616211304e829dc4a02278180897e602252b8088eb6021fd97fabffdfd83ea7f60971fd7a4a7e14899f84fdf7d7db7df5f6117d59291f563167cc96c5e7a2b779e596de7315b79cbc6de715bb79b5695e6951b796245de4df47792f5ede43cdb78a158de1f6ef7832b39e0c7047831901e0c5d0783135de0c33078309b1dcaa67
theorem h986_1 : d986.checked b986_1=true := by decide +kernel

def b986_2 : List Nat := wordBlock 26 60 0x9c650fe6b366696856865a14da965f82a597c7c96150e2585123955c51a556e36955b2a255699e9559d4a4fc145939f55a4c251e93088264c1c348f56f2a3cc5c38f313d63cbe458e2d7be38b5218e0887e381e518dbd1fe36f16a8bb57f62ed5398bb48922ed1658bb3336274fb98828aea1f229687b883a1ede4787b6d861bef3686edcca1ba43886d982a1b653c86b834a1aa2f8869b6021a37c886833a219a1b885e730a16c6628542cda12b2f484ac2d612af2d84ab9a612adeb84ab38612abf2 ++
      wordBlock 26 40 0xc69597f17bcf7c58efbf12217fc45cc330e070fc27b27f06d0f1c10678affff72bf84762fbe502beb4edaf7ca92bcec08aef95b2baded0ae9b22ab941ba6e4787fb797bb6ccf91ab2d467ec7fa92b1cdcbec31cbfafc093ebae7dfadb35beb6769bacacbfeb0400aab9e81eab4bbea92a21a93cf31a39353e87ef76a13f24a76cdea
theorem h986_2 : d986.checked b986_2=true := by decide +kernel

def b986_3 : List Nat := wordBlock 26 3 0x3228b3fc79c33f1dea9f
theorem h986_3 : d986.checked b986_3=true := by decide +kernel

def bad986 : List Nat := ((b986_0 ++ b986_1) ++ (b986_2 ++ b986_3))
theorem ok986 : d986.checked bad986=true :=
  (PointBits.Chart.checked_append _ (PointBits.Chart.checked_append _ h986_0 h986_1) (PointBits.Chart.checked_append _ h986_2 h986_3))

end Seven.GateBits.Sparsebeta1betaPlan53
