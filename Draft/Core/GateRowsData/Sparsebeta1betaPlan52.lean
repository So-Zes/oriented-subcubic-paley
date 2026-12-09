module

public import Draft.Core.GatePointBits
public import Draft.Core.GateChunkBits

@[expose] public section

/-! # Single-request tests for the signed exterior colours -/

namespace Seven.GateBits.Sparsebeta1betaPlan52

open GateTable PointBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def codes896 : Array Nat := (wordBlock 8 60 0xe3000000e3000b00e3000b00e3000000e3000000e3000b00e3000b0000000000000000006500e3006500e30000000000000000006500e3006500e3 ++
      wordBlock 8 4 0xe30000).toArray
def d896 : Chart :=
  let commands : Array Action := #[.directed (.low 1) (.low 5), .empty, .directed (.high 2) (.low 2), .directed (.high 4) .zero]
  ⟨[.tip,.tip,.run,.mark,.run,.mark],[2,14,49,14,49,14],(wordBlock 2 60 0x454747454547475555646455556464 ++
      wordBlock 2 4 0x45).toArray.map (fun i => commands[i]!)⟩

def b896_0 : List Nat := wordBlock 23 60 0x82c3730471ca04fa5c0847f80ee32ff5945e264aba57737466eae4be15bf32736dfb26c8f74d45455a1d4130dd8e5be008afebc55fd75ab91a65100329cbe7926653a4a8ae4951528b28b912dc121c39242a9cc75e9acebd329d351a380bd25ded40b26109606dd2c0db45520c4a82d0912dc121d6623d07787a0ed8f1ddb1664442c18884927508f8ea10272c1ea95c3d52904b95404cc1604f704072a980c155013dc801f03802c69803725 ++
      wordBlock 23 30 0x3050e35e1ac9bbab0f775616eeac15dd57db94cad5c4226b8843571083ae21015a9cfa98abe52c518a539cd4a3e02876bc4fe23f9ef1f5365aa6459fdc89003912005223ffa447fec69d9a8d1b0d1934da31282453934
theorem h896_0 : d896.checked b896_0=true := by decide +kernel

def bad896 : List Nat := b896_0
theorem ok896 : d896.checked bad896=true :=
  h896_0

def codes898 : Array Nat := (wordBlock 8 60 0xe300870000a10b00e300870000a10b00e300870000a10b00e30087000000e300e300e3000000e300e300e3000000e300e300e3000000e300e300e3 ++
      wordBlock 8 4 0xa10b).toArray
def d898 : Chart :=
  let commands : Array Action := #[.directed (.low 1) (.low 5), .empty, .directed (.high 3) (.low 3), .directed (.high 4) .zero, .directed .zero (.high 4)]
  ⟨[.tip,.tip,.mark,.run,.run,.mark],[2,14,14,49,49,14],(wordBlock 3 60 0x20a26320a26320a26320a248208248208248208248208 ++
      wordBlock 3 4 0x263).toArray.map (fun i => commands[i]!)⟩

def b898_0 : List Nat := wordBlock 23 60 0xa1fa4542c8624ce30c9899f90c7310db59e1a3f13cef3e79b8f0d6309da93ecb3f16663a464c745ad8a61b30c573607eeebcd1196de902daa595a574aaa8fa550ef6aa1ccd5221aaa22b65402fea59c8d4aedfe91f115000af1f861f3eef12753818ea6fe1c46a53780846ceab4d5a589ab44a345c9c63d4c0c5511169f3723b3584648448394d90728f20142e28491c49742091414108564210ab01272782160902e4660451a4082be0094f0 ++
      wordBlock 23 12 0xd4e12ba9c1774c55ce98a9dd22ff9a45fbb0710b60bc92bcdbbb647d22c6a20584139
theorem h898_0 : d898.checked b898_0=true := by decide +kernel

def bad898 : List Nat := b898_0
theorem ok898 : d898.checked bad898=true :=
  h898_0

def codes902 : Array Nat := (wordBlock 8 60 0xe3a14700e3a147000000000000000000e3a14700e3a1470000000000000000000000000000000000000000000000000000000000000000 ++
      wordBlock 8 4 0x0).toArray
def d902 : Chart :=
  let commands : Array Action := #[.empty, .directed (.low 2) (.high 2), .directed .zero (.high 4), .directed (.low 1) (.low 5)]
  ⟨[.tip,.tip,.run,.mark,.run,.mark],[2,14,49,14,49,14],(wordBlock 2 60 0x3939000039390000000000000000 ++
      wordBlock 2 4 0x0).toArray.map (fun i => commands[i]!)⟩

def b902_0 : List Nat := wordBlock 24 12 0x94c0c08b84f3803b9652d4ca50c79246b18245aae6401b393c00c91e8a361368f309b47d
theorem h902_0 : d902.checked b902_0=true := by decide +kernel

def bad902 : List Nat := b902_0
theorem ok902 : d902.checked bad902=true :=
  h902_0

def codes904 : Array Nat := (wordBlock 8 60 0xe3000b00e3000000000000000000000000000b00e30000000000000000000000e3000b00e3000000000000000000000000000b00e3 ++
      wordBlock 8 60 0xb00e3000b0000a10b00e3a10b0000000000e3000b00000000000000000000000b00e3000b0000a10b00e3a10b0000000000e3000b00000000 ++
      wordBlock 8 8 0x0).toArray
def d904 : Chart :=
  let commands : Array Action := #[.directed (.low 1) (.low 6), .empty, .directed (.high 5) .zero, .directed .zero (.high 5)]
  ⟨[.tip,.tip,.mark,.mark,.mark,.run,.mark],[2,14,14,14,14,49,14],(wordBlock 2 60 0x555464555555645555546455555564 ++
      wordBlock 2 60 0x56465e4e5546555556465e4e554655 ++
      wordBlock 2 8 0x5555).toArray.map (fun i => commands[i]!)⟩

def b904_0 : List Nat := wordBlock 23 60 0x845b9b026f5e04b3ab8625470b4acd8be61b13cd303f275ac950b572a94f42da9e5aa4f1dea9e31111f2b9a3e2c247aabe8f1fe51e2a5a397b44719f88e1e811be742346ee467de086b3e90d3cc0d08fa15129824a60c4632d88c3b311876023041445dd188b64d116c8e22ce7c455c7868dde09f28213da58279f284ee8c09dd0e139a0826f3c04de7509b2321278981895c830aaa060ff80c154c182a682fd4905fa880bea5817bf682dd19 ++
      wordBlock 23 40 0xd666e7a441d34858964712ec6686d8cbb5311f39616ab6c1539f829c5ee8cc45cf9c8b9f38f73e70ee7ce15b21c0b6337765ce0ac8390d2ef8ca5bf05446c8e7450a4e7a0a98aeb1311d3a34f5fc6995d8d22b31a253e341f9c67b1a8cd621180d223004d45f5e28be66911156621ffbc235cb
theorem h904_0 : d904.checked b904_0=true := by decide +kernel

def b904_1 : List Nat := wordBlock 24 60 0xa913e5a9112da90aaca516e6a4aff1a4a534a27d35a27278a048f5a0463d9de5399ca0f79c963a9c7e199ac7659a32e79a32e39a32e19a32dd997fc198c796974d05962b3b96288392afff92a29f8e921c8e84c38a2ca48a1f4b87f9e887ec8f8463ca801385800b807dba1f7db21a7daa107da2067d99fc7d94987d8f3c7d79cc7d74707d6d8c7d60337a109d7a089875ec4275e98a71ce5f71cba771a5c16fa8a86fa3466d68e76d662f6b43306b3dce6b362b ++
      wordBlock 24 40 0xf078e3f07387f05e17f058bbeccf01eccc51ea66a7e910d3c80446c7fcfec7f989c7f79cc5ca42c5c4e0c57914c39ecec39411c16c12c16155bcff52bcf9f0b919b2b8da2bb8da29b8da28b8da26b8631eb6dfb6b6d4f9b51a11b51760b3fda6b35cd8b2e198b2dc36b1caeab0f4e4ab46a1ab43e9a91569
theorem h904_1 : d904.checked b904_1=true := by decide +kernel

def b904_2 : List Nat := wordBlock 26 52 0x852d86e14b5ff829cf9ddb26fc76c9bb9ced79e6fb6019bed7ce6e2c0997fef1c5f0d1b57c34695f0d18d7c34605efceb97a4442596d6e965308e594c235653088594c20961630857cea794a3b965221385488233521dded4874cd51ced1d47333e517587943a3624fb43352c439a4a740d929d0344a740c529d02c4a70fb12237df43d89910f5d0443a39410bab15428a36109603c425561109502842515c107f61c3d039fcf1dbc3
theorem h904_2 : d904.checked b904_2=true := by decide +kernel

def bad904 : List Nat := (b904_0 ++ (b904_1 ++ b904_2))
theorem ok904 : d904.checked bad904=true :=
  (PointBits.Chart.checked_append _ h904_0 (PointBits.Chart.checked_append _ h904_1 h904_2))

def codes906 : Array Nat := (wordBlock 8 60 0x6500000000000000000000006500000065000000000000000000e300e300e300e3000000000000000000e300e300e300e30000000000000000 ++
      wordBlock 8 4 0x65).toArray
def d906 : Chart :=
  let commands : Array Action := #[.empty, .directed (.low 1) (.low 5), .directed (.high 2) (.low 2)]
  ⟨[.tip,.tip,.run,.mark,.run,.mark],[2,14,49,14,49,14],(wordBlock 2 60 0x20000020200001111000011110000 ++
      wordBlock 2 4 0x2).toArray.map (fun i => commands[i]!)⟩

def b906_0 : List Nat := wordBlock 23 15 0x13e42ce0bc28ba742a5752c893a5851eb0e22b2113f7758598afcac31f11f46f1fce6e34783060bb80ad5e8
theorem h906_0 : d906.checked b906_0=true := by decide +kernel

def bad906 : List Nat := b906_0
theorem ok906 : d906.checked bad906=true :=
  h906_0

def codes910 : Array Nat := (wordBlock 8 60 0xe300690000000b00e300690000000b00e300690000000b00e30069008700e300000000008700e300000000008700e300000000008700e300000000 ++
      wordBlock 8 4 0xb).toArray
def d910 : Chart :=
  let commands : Array Action := #[.empty, .directed (.low 1) (.low 5), .directed (.high 3) (.low 3), .directed (.low 3) (.high 3), .directed (.high 4) .zero]
  ⟨[.tip,.tip,.mark,.run,.run,.mark],[2,14,14,49,49,14],(wordBlock 3 60 0x43004043004043004043081000081000081000081000 ++
      wordBlock 3 4 0x4).toArray.map (fun i => commands[i]!)⟩

def b910_0 : List Nat := wordBlock 23 27 0x18df526d55ec51ce2ea19ffd32d6222107e43972c7a0af6edf5ed8bdd830bd6b5f2c80b380f1666bd298539519c68a022bd3be4aa757113b610a725aa0dd7509a33ab31102a60f4348569c0899d2
theorem h910_0 : d910.checked b910_0=true := by decide +kernel

def bad910 : List Nat := b910_0
theorem ok910 : d910.checked bad910=true :=
  h910_0

def codes912 : Array Nat := (wordBlock 8 60 0xe3008700e3a18700e3008700e3a18700e3008700e3a18700e30087000000e3000000e3000000e3000000e3000000e3000000e3000000e3000000e3 ++
      wordBlock 8 4 0xe3a187).toArray
def d912 : Chart :=
  let commands : Array Action := #[.directed (.low 1) (.low 5), .empty, .directed (.high 3) (.low 3), .directed .zero (.high 4)]
  ⟨[.tip,.tip,.mark,.run,.run,.mark],[2,14,14,49,49,14],(wordBlock 2 60 0x464e464e464e465454545454545454 ++
      wordBlock 2 4 0x4e).toArray.map (fun i => commands[i]!)⟩

def b912_0 : List Nat := wordBlock 24 60 0x773af071d83871c51471c4f871c4ea71c4dc5f59b559a85655f10a51e0f14a9bb44627b243e8b340194f3b1fac3459e933584732d8cd2ff28a2ff21a2ff1f02ce8aa2cddf22ba7db2a08db2a08cd2a0761277aaf27780124f6632183392001591f86121ef2b31d4dfc1a06841a06681a064c188194187c3817a8e3128d3111d9a210728f100a110f795d0d28c60a1244092e780842ac0807ba06f42a06f41c06a74706a72b05878505874d007fd100668200494d ++
      wordBlock 24 9 0x86571b86570d8656ff8656d5861daf776146773b28773b0c773afe
theorem h912_0 : d912.checked b912_0=true := by decide +kernel

def bad912 : List Nat := b912_0
theorem ok912 : d912.checked bad912=true :=
  h912_0

def codes920 : Array Nat := (wordBlock 8 60 0xa1e3a1650000a1650000a165a1e3a165a1e3a1650000a1650000a165000000e3000000e3000000e3000000e3000000e3000000e3000000e3000000e3 ++
      wordBlock 8 4 0xa1e3a165).toArray
def d920 : Chart :=
  let commands : Array Action := #[.directed (.low 1) (.low 5), .empty, .directed (.high 2) (.low 2), .directed .zero (.high 4)]
  ⟨[.tip,.tip,.run,.mark,.run,.mark],[2,14,49,14,49,14],(wordBlock 2 60 0xce5e5ecece5e5e5454545454545454 ++
      wordBlock 2 4 0xce).toArray.map (fun i => commands[i]!)⟩

def b920_0 : List Nat := wordBlock 24 60 0x593a7752ea3a50dd024cc10849ad3446bc3a45b59e4020953c062538efa338a55f385a5637c3203753ba36982736267236015034fab434d53334193a33a8b0323f462e8e242e006f2dffab2cd5ae2cb5862bf3b52bf21f2bf1cb2ac2f529e04c288ef1288dcb263b5926208d2474b924743b2473931dd33a1d34b81ae79c1a0ce919fcd519326517964b1795e916908116901f168f23128a270f1f01094fcf0812d20703cf05ad3304a69704195202e95f020c1a ++
      wordBlock 24 36 0xc4028dc40167bee27fbee033ad71ccad6fe29159f49158ce8ab9e18ab97f87cdfd87cbb17e92557e919176347076334a718ca4718aba69258f691fd1691d856916a168af45676387675d67675747675621669bb366825266773866742866723e6593105ffa795ef3dd5b47af
theorem h920_0 : d920.checked b920_0=true := by decide +kernel

def bad920 : List Nat := b920_0
theorem ok920 : d920.checked bad920=true :=
  h920_0

def codes922 : Array Nat := (wordBlock 8 60 0xe30000000000e300e3000b0000000000000000000000e3000b00e30000a1e300e30000000000e300e3000b0000000000000000000000e3000b00e3 ++
      wordBlock 8 60 0xb000b000b0000a10b00e300000000000b00e3000b0000000000e3000b0000000b000b000b0000a10b00e300000000000b00e3000b0000a1e3 ++
      wordBlock 8 8 0xe3000b).toArray
def d922 : Chart :=
  let commands : Array Action := #[.directed (.low 1) (.low 6), .empty, .directed (.high 5) .zero, .directed .zero (.high 5)]
  ⟨[.tip,.tip,.mark,.mark,.mark,.run,.mark],[2,14,14,14,14,49,14],(wordBlock 2 60 0x455446555554645c45544655555464 ++
      wordBlock 2 60 0x56665e455646554656665e4556465c ++
      wordBlock 2 8 0x5546).toArray.map (fun i => commands[i]!)⟩

def b922_0 : List Nat := wordBlock 23 60 0x47aab88f35551e3fca3c54b478a908f0a751ca89a3950f472a128e54191c92c2387a04709e48ce6510cbc521922b4324507e58c0830499041f61fe942395fec729b00c2789184148286acc4f94189399b118cc2230eb44607f88bba9116c9a22d91c459cc88ab950f84221eff1c30ead058f5509f28813da4c279f404ee8909ccfe1379e026f3a84d91c094c640e986c1aada0312b406155e0c2004182a702fd4905fa880bea6c17bf402ea87 ++
      wordBlock 23 40 0x8d028b19fa5e3302c460b528bfbf117f7de2fef945fdec8bebc517c21a2c55fc44553885fd3107f5211438c21db3843b5b0239c604333be104d797f9ef00c25c2d2536278e5ab93caf95e9581d229e8585395c2a549393bf70a7717b4d3c5896f749235b824059b47cae68f8b151eeb4a3d55f
theorem h922_0 : d922.checked b922_0=true := by decide +kernel

def b922_1 : List Nat := wordBlock 24 60 0x79bd9578638477f35075e18a75ded775ded271d10d71cbb171c90371c3a77004f86f8dd66d6b956d66396d638b6d5e2f6b38d96b337d6b30cf6b2b736b285e68f5a2647be6631ec6630eb3630eb1630ea9630ea762492a61e3556172c96162ac61554660ac7d60a72160a473609f175d31af5cff245cff235cff1f5cff1e5b24735b019d5aceb8597e3a52df784e7a004c474448525947bd7b46df0f46a16d469ebf46996346915946915346894f4683f34683ed ++
      wordBlock 24 40 0x99851d975261969bc4969bc3969bbf969bbe96208392a7fb928d2f927d218e84b68a1f3e87ec828235688003767ff3627efbb87e457c7dba247db7767db21a7daa107daa0b7da2067da2017d9caa7d99fc7d974e7d91ea7d89ea7d89e87d89e57d89e07d81d67d79cc7d5d857c0dca7a96407a089379f07a
theorem h922_1 : d922.checked b922_1=true := by decide +kernel

def b922_2 : List Nat := wordBlock 25 60 0x611a633056fe57a095cbcf9f65e7a4d2f3a789726e60b8e4e35c7270ae3938171c9bcb8788e5bcda62de6d216f368cb79b425b63cc2d62a816a397eb4fc975a1da32d04c5966b45cb34cc459a25d2cb9bd165b878b2d6e05966142c7816957ede2ab39315486afaa42ac5520ceaa8fff9547ea5a929f9d494a72a49a81524be9a89d4ad44e4faa267c551328ba80ee153bd52a9d34594e4c76a7258fd39170e9c88d94e3c62a71c2cd38c13e9adcdd4d242ba69214d3490a29a484d ++
      wordBlock 25 40 0x82d8dfc15f09de8326ef2c16c795601bca8fdde3ccf6f139d3788407bc3ca59e0f1c6f076317839c3bc1785de0b176ef24ef773a09bb31bd5d4d812e91b8b748d2cb58dab9aba58ad59b486a1cc5b4f9545a76a34d0391f67fee6b3fadcd9004b4c7f7a263fa16b1fc9198fcf1cc5cf9e62e273316fe298b69a4c38eb5
theorem h922_2 : d922.checked b922_2=true := by decide +kernel

def b922_3 : List Nat := wordBlock 26 60 0x585cc7d61731c585a1916163085856141606ed2578f0595d4ae856fe9a94a40f2527afd548d481522dbfd488ce95221385488233521dded4874cd51ce26545dc385176de943a8be50bddfd42f224509e61d4137fb503332d3ed37e4b64a752b52154a79691292d254a1909d26fa6949bb2752613f5492e78522454b4891515224297488df7d22353148894a50f650e43a8f010dc92643719f10cfd7b42ed7490a3e48428041109880c425bfa909603c4256b7d09558442540a10945704202f91080b8c ++
      wordBlock 26 27 0x21d1fd077f7bc1c13e806a8d2a5a65ed9691d52183b93460ec19581ff0e60619e17f4aed5f460c57c39c55e97c4d7a5f0e5e966c97a44425e8fb997a0c065e2ee217842f159be059653b45593512964c55a58d69d161e65c
theorem h922_3 : d922.checked b922_3=true := by decide +kernel

def bad922 : List Nat := ((b922_0 ++ b922_1) ++ (b922_2 ++ b922_3))
theorem ok922 : d922.checked bad922=true :=
  (PointBits.Chart.checked_append _ (PointBits.Chart.checked_append _ h922_0 h922_1) (PointBits.Chart.checked_append _ h922_2 h922_3))

end Seven.GateBits.Sparsebeta1betaPlan52
