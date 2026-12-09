module

public import Draft.Core.GatePointBits
public import Draft.Core.GateChunkBits

@[expose] public section

/-! # Single-request tests for the signed exterior colours -/

namespace Seven.GateBits.Sparsebeta1betaPlan109

open GateTable PointBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def codes1890 : Array Nat := (wordBlock 8 60 0xc300000000000000c3000061c361076107610761c36107610761070000000000c300000000000000c3000061c361076107610761c3610761076107 ++
      wordBlock 8 4 0x0).toArray
def d1890 : Chart :=
  let commands : Array Action := #[.directed (.high 3) .zero, .directed .zero (.high 3), .directed (.low 1) (.high 5), .empty]
  ⟨[.tip,.tip,.mark,.run,.mark,.run],[2,14,14,49,14,49],(wordBlock 2 60 0xefffef64446444ffefffef64446444 ++
      wordBlock 2 4 0xff).toArray.map (fun i => commands[i]!)⟩

def b1890_0 : List Nat := wordBlock 21 60 0x57b452bc4b93dfdc9efe44f54927aa2121c6a9062b432f7a1824d09ade84ac1403d61ffe88fc56c7dd5a3e5139f1de4e02066f8f9361be9b033ccb16c6535a3201798f604aee3256f0f2a90d1532f84c68a2633b12d9d896cc447ca8238f811b2108ce5026f54137a50992704c9242490411f2a08e3e0467281b28c0d4040689e033aa0137d609bd504c9e82649c0ac1a04e030188700aec80310e015d9 ++
      wordBlock 21 40 0xbf70a5f982af92477c908be1e3df0eb2ed599762c2ba2eadd01e6d53f76a74db15fcd8afdac4d43623f3b10a0d884fa59a012c4f6924d94906a2312111865a85fe7c2df16135bd0958281e4840f1ea0690d034707dc963ec489f289cf8ef27bddf3de441a0784cfe66
theorem h1890_0 : d1890.checked b1890_0=true := by decide +kernel

def b1890_1 : List Nat := wordBlock 23 60 0x57ddc8afbb615f36d2be6ce5762e6aebb154d220a9a1935034aea05ea5389eba711294d520a9a8ea534836a68dbf4c953299149932290a6428f4c7f9498ff152e3a325bf3c4a3e0694669d28341a506724a07aa940f112605024b89642def885b339034702066323fcb247f9634ff1721fe2df3ef57a7dd584f8e2e1f14523deeea7bc864f6f7b1edc483b24b4762940eaa749d523b34b352695134ceb2d99d0ff316e9c62d280c263c18471c ++
      wordBlock 23 40 0x913fd52274f243550c867f38799cd0f28e21b107435cb285bd770b657e09e1cc1398b793d44f26fd1deab2bbcd5b76a424ed2821d48a7ba8ea1621fe0c41f99804aa30014a5cfed4b9dd8172102ae3f575bae84b747996a9f7ad4e9359eb1cb3b611626a12c47e6588a60b114a9621412c427c
theorem h1890_1 : d1890.checked b1890_1=true := by decide +kernel

def b1890_2 : List Nat := wordBlock 23 60 0xc08eb18085cb00d8de015bfbf2f7d7e498af489ade8bd9bcfbff79e28ef3afade7347bbf55977d526ef94dddeff4b3d6d567ad9ecf45e59e8b9b11ce56219a2c34c3d8642bb0c2fb617b3ec07dcd80b15b006175f5b82bb16d575d7eaeb5bd5d60c2b824656fc82a37d2d46e4ea86e6f50d4d4a0692d40bcea7eb1c4fce2e976cd92ed9ae5d8884bb10f9623df2bfbf257d884af8629463db28b1f2514f1ca272091db9b23ac7e453fa48a298 ++
      wordBlock 23 40 0xdf8cadbef93379c81ef364ede6c95bcb913797206f28efdd1a8fb9ff877192b6e2242db724bb6c46f69af36d35d0da5bb9b4b71b659416caa78d8fffbb1ca5f61281ec14efce08219bcff3303c5e5ff81caa35d9511232808164f8f8c9ed8d939acb26736e4c107c21d0b843a0f081e6e103cb
theorem h1890_2 : d1890.checked b1890_2=true := by decide +kernel

def b1890_3 : List Nat := wordBlock 24 60 0x81b9f681b1ec812c81811c6d81044180f6db7f1f497f0f357e73bb7e66557ce9d17ce9cc7cdc6b7cdc667c8edf7c7ecb7c15b97c0daf7c0b757bfb617be3357bd5cf7a8bb07a83a67a81ab7a818b7a71977a71777a59287a569c7a53ee7a4bc2797b0a796af676ea8476da7076674476573075bb8d75b8d175b8d075b62375b62275ae2775609a75609575508675508174e76a74df60746422745c187459fe7449ea73ae3a73a0d4732ae7731d8172da2a72d220 ++
      wordBlock 24 40 0x8b6ec58b5eb18b46448b38de89eee489e6da88e85f88e83a88e05588e03088de1588db8d88d38388ce0188b5b288a84c86a880869b1a851e9685113084c3ce84b3ba841816840ab083bd0d83acf98394ac838746834c15834c138343f6833eaf833ead833bec82c09c82b892820ae2820ac281fd7c81fd5c
theorem h1890_3 : d1890.checked b1890_3=true := by decide +kernel

def b1890_4 : List Nat := wordBlock 24 60 0x9e407f9e3dd19e3b239e33199a4e9b9a3e8799a2e199957b9947ee9937da98cec298c6b8984b6898435e97958e978828963e3c963632960b9f95fe39958851957aeb94b45294ac48932a6893225e93203493102092f7cb92ea6591a07e91a06d91987491986390674c9059e6901e9c90167f901136900e75900c5a8ffc468fe4068fe3f78fd6a08fd6918e82998e72858e09468e013c8dff4b8def378d02aa8cfaa08bf2138bf1f88be1ff8be1e48b78c08b70b6 ++
      wordBlock 24 40 0xb3f3abb3f0fdb3e8f3b3e397add634adce2aaccf8eacc784ac544aac5449ac46e4ac46e3a7ff4fa7f1e9a7333fa72b4aa725d9a72340a5f20ca5e4a6a5a954a5a14aa59beea59940a56ee0a5617aa35edda35ed9a35c2fa35c2ba17cd2a16cbea0d125a0ce54a0cba6a0c3bfa07618a066049e69069e58f2
theorem h1890_4 : d1890.checked b1890_4=true := by decide +kernel

def b1890_5 : List Nat := wordBlock 24 22 0xc45d86c44d72c25033c2401fbb7ce2bb6f7cbaf98fbaec29ba18a5ba18a3ba109bba1099b707abb704d3b6fcc9b6f797b587c8b57fbeb5046bb4fc61b3fde2b3f5d8
theorem h1890_5 : d1890.checked b1890_5=true := by decide +kernel

def bad1890 : List Nat := ((b1890_0 ++ (b1890_1 ++ b1890_2)) ++ (b1890_3 ++ (b1890_4 ++ b1890_5)))
theorem ok1890 : d1890.checked bad1890=true :=
  (PointBits.Chart.checked_append _ (PointBits.Chart.checked_append _ h1890_0 (PointBits.Chart.checked_append _ h1890_1 h1890_2)) (PointBits.Chart.checked_append _ h1890_3 (PointBits.Chart.checked_append _ h1890_4 h1890_5)))

def codes1948 : Array Nat := (wordBlock 8 60 0xa1000000a10b0000a1a9000000000000a1000000a10b0000a1a9000000000000a1000000a10b0000a1a9000000000000a1000000a10b ++
      wordBlock 8 4 0xa1a9).toArray
def d1948 : Chart :=
  let commands : Array Action := #[.directed (.low 4) .zero, .directed .zero (.low 4), .empty, .directed (.high 4) (.low 4)]
  ⟨[.tip,.tip,.mark,.mark,.run,.run],[2,14,14,14,49,49],(wordBlock 2 60 0xaaa6a4a7aaa6a4a7aaa6a4a7aaa6a4 ++
      wordBlock 2 4 0xa7).toArray.map (fun i => commands[i]!)⟩

def b1948_0 : List Nat := wordBlock 24 30 0x9568298c937581f2c081eab67ec42d75099175058c6ccd556cc6a26b93c76b2feb6a1ba3312ecf312cb428682928629c1f78161f74111f72ba1f71631aaa141aa85b118a4a1188f311879c1184ee08c9ee08c89708c74008c492
theorem h1948_0 : d1948.checked b1948_0=true := by decide +kernel

def bad1948 : List Nat := b1948_0
theorem ok1948 : d1948.checked bad1948=true :=
  h1948_0

def codes1954 : Array Nat := (wordBlock 8 60 0xa10b0000a10b0000a1000000a1a90000a10b0000a10b0000a1000000a1a90000a10b0000a10b0000a1000000a1a90000a10b0000a10b0000a100 ++
      wordBlock 8 4 0xa1a9).toArray
def d1954 : Chart :=
  let commands : Array Action := #[.empty, .directed .zero (.low 4), .directed (.low 4) .zero, .directed (.high 4) (.low 4)]
  ⟨[.tip,.tip,.mark,.mark,.run,.run],[2,14,14,14,49,49],(wordBlock 2 60 0x60604070606040706060407060604 ++
      wordBlock 2 4 0x7).toArray.map (fun i => commands[i]!)⟩

def b1954_0 : List Nat := wordBlock 24 60 0x7e24a57db3c07d30727cdbe67c877d7c29d67c042f7ba6887b51fc7b233a7aa9467a25f87a0073791f5b78cb7e77417876ecad76ec9f76a207768f61768ee3745c197411a473d8cb726b57719d397151f97096186fc8166fc80f6f611c6f578a6f57366e3e256cb43b6c4cae6ba3e96b3d126b0e576ac2d16a23b469cf753178b131317d2ea2e1293d9428642426dcb71c53931aab6b17933006afdb062fea05282f008029007ed20078ce00721b0064ed0060e8 ++
      wordBlock 24 40 0x8c2cd68b9ffd8b54f58b263a8a86ad8a1f9e89cb0b899c50891902890f7788797587c76b8688898620e7859e028537018536e584febb84fe9184e20583acfb83586182a65f812eb880d0ee808bd5808ba4804da0804446800c3f7fefba7f18037efc737ef2a27ecd5d7eba5c7e94b57e65d07e5d027e370e
theorem h1954_0 : d1954.checked b1954_0=true := by decide +kernel

def b1954_1 : List Nat := wordBlock 24 47 0x9623f595ebaf95970e958dde958492957a899555ad95151e9514bc94e51394d25f948742946b1f94582c944f11941f8493e7d193a59a93487592fd5892c5279241d991da9991be8b91574b90caa3906cd29034a18fc4078f85148f84818f40aa8f246b8e68c98e4c448e3a0e8e30838e0b0d8d9a818d58fd8d29e78cf13f8cdedf8ccc478cb98c8cb0248c6530
theorem h1954_1 : d1954.checked b1954_1=true := by decide +kernel

def bad1954 : List Nat := (b1954_0 ++ b1954_1)
theorem ok1954 : d1954.checked bad1954=true :=
  (PointBits.Chart.checked_append _ h1954_0 h1954_1)

def codes1956 : Array Nat := (wordBlock 8 60 0xa10ba100a1000000a1000000a1000000a10ba100a1000000a1000000a1000000a10ba100a1000000a1000000a1000000a10ba100a1000000a100 ++
      wordBlock 8 4 0xa100).toArray
def d1956 : Chart :=
  let commands : Array Action := #[.empty, .directed .zero (.low 4), .directed (.low 4) .zero]
  ⟨[.tip,.tip,.mark,.mark,.run,.run],[2,14,14,14,49,49],(wordBlock 2 60 0x64404040644040406440404064404 ++
      wordBlock 2 4 0x4).toArray.map (fun i => commands[i]!)⟩

def b1956_0 : List Nat := wordBlock 24 60 0x75742075701b742dc07291177291156f57366d22196d1f6b6c7ba86ba4676b46a16b469f6b469e6b469d6b0e2d6ad5eb6ad5e96ad5e86ad5e76a236069b2d869b2d669b2d569b2d467179667163f671391670f8c669f0065f52b65f3d465f12665ed2165b4db6584c96583726580c4657cbf651ef52ea1282b82562b7cfa2b6d792b6acb2b625f2b610826da9c245411244eb5243f34243c8624341a2432c317970415f78715f22b15e2aa15dffc15d79015d639 ++
      wordBlock 24 40 0x893e8d890f77890672869ad6869ad584fe918390ca823ddd823c868112db80f65680e42880e4247fcaef7f18037f01ba7ec3b67eba5c7eaeaf7e94b57e370e7dff077de2827d77d07ca2657c9e607c877d7c29d67c042f7ba6887b6e817b51fc7b3fc17aeb337ae2037aceae7aa9e379293079292d768f61
theorem h1956_0 : d1956.checked b1956_0=true := by decide +kernel

def b1956_1 : List Nat := wordBlock 24 60 0xb1b059b1b056b18acbb18acab1818db1818bb0140d962cbc95f50995cf4f95cf4e95980a958dde9568619555ad94b04d948742944f1193de53939c3693648392fd5892c52792843692124c91da9991b494910bb090f95090d3fd90ca7f909a67909910906cd29034a18e7a8f8e68c98e3a0e8ddc4b8dad358da36f8da36d8d16eb8cf48e8cdedf8cb0248c93e58c52618c234b8b54f58b263a8ae4078ac8778a99618a86658a640889db2d89d87f89cb0b899c50 ++
      wordBlock 24 14 0xc8bc4fc8bc4ec8b2e0c8b2dec8a033c8a02fc5825fc10123c10122c0f7b4c0f7b2c0e507c0e503be5dfb
theorem h1956_1 : d1956.checked b1956_1=true := by decide +kernel

def bad1956 : List Nat := (b1956_0 ++ b1956_1)
theorem ok1956 : d1956.checked bad1956=true :=
  (PointBits.Chart.checked_append _ h1956_0 h1956_1)

def codes1972 : Array Nat := (wordBlock 8 60 0xc30000a100a10ba100a1000000a1a900c30000a100a10ba100a1000000a1a900c30000a100a10ba100a1000000a1a900c30000a100a10ba100a100 ++
      wordBlock 8 4 0xa1a9).toArray
def d1972 : Chart :=
  let commands : Array Action := #[.empty, .directed .zero (.low 4), .directed (.low 4) .zero, .directed (.low 1) (.high 5), .directed (.high 4) (.low 4)]
  ⟨[.tip,.tip,.mark,.mark,.run,.run],[2,14,14,14,49,49],(wordBlock 3 60 0xc020a20800c0c020a20800c0c020a20800c0c020a208 ++
      wordBlock 3 4 0xc).toArray.map (fun i => commands[i]!)⟩

def b1972_0 : List Nat := wordBlock 24 60 0x90348c9034868f2dfd8ebd2d8e39e48dc9208da3808ceef38ce8408ccc1d8caffa8c93d78c91298b2610899c26899c21881bf08772d1869adb866bd384fe9180edab80e4438060c47f3d847f2eca7f2ac57ef27f7ec39a7eba397eb4dd7e36eb7c29b37c29b07ba66579b5fe79327f792917783e51768f617291217274e971fad270ea6c6f57366b59746b46a46ad5f56ab9bd69bc2769b2bf52887542ac803c655a319a92317cb629769e293c3d1c85571c5a46 ++
      wordBlock 24 18 0xc5825fc3f866be5dfbbb4a3ab0140dad837c965c2e95e22b95cf5b95bb6c95b36295847d95685a955598954ae094c85d944efc92c512
theorem h1972_0 : d1972.checked b1972_0=true := by decide +kernel

def bad1972 : List Nat := b1972_0
theorem ok1972 : d1972.checked bad1972=true :=
  h1972_0

def codes1974 : Array Nat := (wordBlock 8 60 0xa100a100a100a100a100000000000000a100a100a100a100a100000000000000a100a100a100a100a100000000000000a100a100a100 ++
      wordBlock 8 4 0xa100a100).toArray
def d1974 : Chart :=
  let commands : Array Action := #[.empty, .directed .zero (.low 4)]
  ⟨[.tip,.tip,.mark,.mark,.run,.run],[2,14,14,14,49,49],(wordBlock 1 60 0x2aa02aa02aa02a ++
      wordBlock 1 4 0xa).toArray.map (fun i => commands[i]!)⟩

def b1974_0 : List Nat := wordBlock 24 30 0xc277f5c277e2bbe04dbbe049b796adb796abb796aab796a9ae6e1dae6dfba91e34a91e33a91e32a91e2fa2021fa2021da2021ca2021b944f038e39f28537098537087e370776ec9c76ec986fc8266fc824669f6765b512651e65
theorem h1974_0 : d1974.checked b1974_0=true := by decide +kernel

def bad1974 : List Nat := b1974_0
theorem ok1974 : d1974.checked bad1974=true :=
  h1974_0

def codes1980 : Array Nat := (wordBlock 8 60 0xa100a100a100a100a100a1000000a100a100a100a100a100a100a1000000a100a100a100a100a100a100a1000000a100a100a100a100a100a100a100 ++
      wordBlock 8 4 0xa100).toArray
def d1980 : Chart :=
  let commands : Array Action := #[.empty, .directed .zero (.low 4)]
  ⟨[.tip,.tip,.mark,.mark,.run,.run],[2,14,14,14,49,49],(wordBlock 1 60 0xaaa2aaa2aaa2aaa ++
      wordBlock 1 4 0x2).toArray.map (fun i => commands[i]!)⟩

def b1980_0 : List Nat := wordBlock 24 60 0x81ea54804da080280080027c7fefba7fca367f2b277f18657efc427ef2e17ee01f7ecd5d7ec3fc7eba9b7e8be77e82867e5d027e53a17db3c07da0db7d68957d39b07d304f7cc9b77c3fd97ba6c77b49547b494d7b23337aced1794e9b791f5b76a207768f61768ee3753da1753440750ebc75055b7504f9741afe73f4ee72a3e3726b576f611c6f578a6f57366d24ff6cff7b6cecb96cc7356cc7046c72476c5fd26b3d126ac2d169cf7566a8df65986465318d ++
      wordBlock 24 40 0x8f246b8e848a8e5f068e4c448e26c08d87b18d74ef8d29e78d17258cf1d28ce8718cdf108ccc4e8cc2ed8cb98c8cb02b8c94088c2cd68b963a8b26418a998b8a57ba8a3b978a1f748a035189a6a6892b60892b448918e686a43c86888984febb84fe9184e205836b468361f382193982067781fd1681eae7
theorem h1980_0 : d1980.checked b1980_0=true := by decide +kernel

def b1980_1 : List Nat := wordBlock 24 47 0xc58262c2a6c2c277f3be5dfabbfc6dbbe045b0140baea63bae6e1c9a89549a76c99a6cc3991b90991b8d98152d98152897913597913495b2cf9596ac958d4b9583ea957a899567c7955e6695550594e51394b5f694a33494582c94456a9416b6940d5593e7d193de7093487592c47f929f8e9270a99254869241c491c7ba91c7ac91be7d91319690d412905f50
theorem h1980_1 : d1980.checked b1980_1=true := by decide +kernel

def bad1980 : List Nat := (b1980_0 ++ b1980_1)
theorem ok1980 : d1980.checked bad1980=true :=
  (PointBits.Chart.checked_append _ h1980_0 h1980_1)

def codes2026 : Array Nat := (wordBlock 7 60 0x30800000000000308700000000003080000000000030870000000000308000000000003087000000000030800000000 ++
      wordBlock 7 4 0x3087).toArray
def d2026 : Chart :=
  let commands : Array Action := #[.empty, .directed .zero (.low 3), .directed (.low 3) .zero]
  ⟨[.tip,.tip,.mark,.mark,.run,.run],[2,14,14,14,49,49],(wordBlock 2 60 0x400060004000600040006000400 ++
      wordBlock 2 4 0x6).toArray.map (fun i => commands[i]!)⟩

def b2026_0 : List Nat := wordBlock 24 54 0x9572e1955fbd94a08d949ddf8e96038e91fe8cc59b8ca8e586c75186c4a37eef0d7ee57b7ea6cf7ea5787985c279846b72e38b72df866bac866bab2f6ba8816ba47c6b16306b14d96b122b6b0e266a2b5c6a2a056a27576a235231aa1331a4b72955502953f921b17e21b02721aed021ac22209d21209bca1c8dc31c8b1512c94112c53c12c3e512c28e126079125b1d0d421a0d3f6c0d3b670d3a100b1d650b1ab7
theorem h2026_0 : d2026.checked b2026_0=true := by decide +kernel

def bad2026 : List Nat := b2026_0
theorem ok2026 : d2026.checked bad2026=true :=
  h2026_0

end Seven.GateBits.Sparsebeta1betaPlan109
