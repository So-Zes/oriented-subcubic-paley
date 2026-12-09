module

public import Draft.Core.GatePointBits
public import Draft.Core.GateChunkBits

@[expose] public section

/-! # Single-request tests for the signed exterior colours -/

namespace Seven.GateBits.Sparsebeta1betaPlan141

open GateTable PointBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def codes2646 : Array Nat := (wordBlock 8 60 0x9000900090009000900098109810981098109810981098109810900e3006500e3006500e3006500e3006581e3816581e3816581e3816581e38165 ++
      wordBlock 8 4 0x90009).toArray
def d2646 : Chart :=
  let commands : Array Action := #[.directed (.high 2) (.low 2), .directed .zero (.high 3), .directed (.low 1) (.low 5), .empty, .directed (.high 3) .zero]
  ⟨[.tip,.tip,.run,.run,.mark,.mark],[2,14,49,49,14,14],(wordBlock 3 60 0x71c71c71c30c30c30c30c698698698698288288288288 ++
      wordBlock 3 4 0x71c).toArray.map (fun i => commands[i]!)⟩

def b2646_0 : List Nat := wordBlock 22 60 0x5494dd52534537b314dc8051a7a53bd394ef1d51c4bc470fcd1c33447038cf48e23c77c8ed8523b6134e8aa13a1e44dfb8d37e504dcc4b323bdcc8e33322f84c8a592a56bca95aa2a4a7ca929a29c3d4a6f6d2095c87efaf1fbea47db641f67707a4a91b35286cd441b2bf86caf81a091067ff8195a08654fa1744f05d07815eea45795d1582cc560a7157fbc55fe30f10183c3420da0d03682a0d9ab0366a20d0ac434129 ++
      wordBlock 22 40 0xcd82ff33b07ccec1330547cc15072bfa6cafe871df0ec7792ac0cc3b007ca944f7a50dbe4b8fc92a2fe3865a8e103a382838e06fe28a4c8a2622216ad885a9e2152588547e09e8980850201fb876c0eddb038762ae1d34df743f61d0f1463c8f18ef2c581a59601315497ed525f8
theorem h2646_0 : d2646.checked b2646_0=true := by decide +kernel

def b2646_1 : List Nat := wordBlock 23 60 0x8ffaf51fefca3914e4720508c35071863ee28f37c51c23890baf102232203e4c4070488097307e4560fc28c1978f82e41903ebd207c5440f72081ecb8ff1955fe2c8bf7f7e7da58cfb4809f67dd3ece327b9558f72181e5a623cb33c7765c4eec569d2f3d39edea7341e0e680b1ccfb4399d1c721a9ee4322dc70f1b8513d6f42f2de7fc5ba54eb72ff06cd8a4d9ab29b14aab5ab476b506ed4f595a63b8b4581768aea6d070719e06ab3630b ++
      wordBlock 23 40 0x9d37e53a669a728764e4ea09c4a55388e8a7116fce221b9b3fc9367c826b7234d6cbe9a948b351fe669622cd2c3f9a557b34aade60bf54c1725982cc530505659b6e4b36d2966aa92cd52a562024ac340945bd528b49a4af34c95c1d92973b249d4e49347c901c992020b22814242536484501
theorem h2646_1 : d2646.checked b2646_1=true := by decide +kernel

def b2646_2 : List Nat := wordBlock 23 60 0xb9e7b972b5d2e55945c81acb900496e2f8edc5ebdb8b1fb716276c5d0ad879edb0db5b5e8856bc7dad41dcda816db3de6d67b9cacf6d5d9eb5fb39043671756cc9b25991dcb2dbc365b166c7447d8e7cbb1cb05638feabdd79d7b8a7aedfbf5db64eb8bc556fcd2add9235b6d5eb6d49d5ca2cab8fc157196aae2cb559aeea99c3d53356a95fb352bd1aa35c8146b2e28504dd09fd79f7caf3eb44a7d6274faa029f50f53dcd4676f374eddaa ++
      wordBlock 23 40 0xc5a7218b4b471690462ba27c572c788f60b11dfd6217f8c42ce1859bcf0b253e11d70c2395983037f0606d60bdcfc17b9582709704d4ee052fcc09d9981382300561e0093bbf7f6d7ef8baf5d525eb858bd6d9d7ad82af284d5e45c4bb9fb376d022ed8de5d156fba295773d28ee7a505cf3df
theorem h2646_2 : d2646.checked b2646_2=true := by decide +kernel

def b2646_3 : List Nat := wordBlock 24 60 0x8a8eea8a74378a72af89931e89931489919689918c85802e857c5a8362fe835fee7ec1af7ec0eb7e51eb7e51de7e4e177e4e0a7cf04a7ced3a7c34bb7c34ae7c31ab7c319e7be9af7be69f7504ef75042b7408557406cd6ff49c6ff3d86cdb966cd94a6b44df6b410b6aa8db6aa68f68c71f68c65a68c59668c34b686a926869ce66a9ef66a86466a7a066a6df65ad5465abca65ab0865aa426426be6426b864247264246c634419634291632ab06329ec62d51d ++
      wordBlock 24 40 0x9e14f89d12ff9d0e679c00d69bfd029b0af19b0a309b096c9b071d9a020f99ffc398edc198ec3b98eb7798eab197f12a97efa197eede97ee19944c7b944bb793dbf293dbe693db2e93db22923f45923e8191a27b91a0f390c2ec90c2e090c0a090c0948d88088d86808b4cd28b49c28a8fb88a8fae8a8ef4
theorem h2646_3 : d2646.checked b2646_3=true := by decide +kernel

def b2646_4 : List Nat := wordBlock 24 60 0xaa1002a9d747a9d683a9ab9fa96783a96776a963afa963a2a90c76a90966a74a53a74a46a74743a74736a6ff47a6fe85a6fc37a6fab1a6686ba66497a595cca59380a561dba55e07a53c4aa53876a52256a51dbea44144a43caca41968a417e0a31521a312d4a3114ca31089a2ca14a2c57ca155d2a15386a10722a10594a104d6a1040ca0d79ea0d48ea04e90a01a84a01a7aa019c0a019b69f1dea9f1de09f1c629f1c589eafaa9eab129e33969e2fc29e1990 ++
      wordBlock 24 40 0xb51ce5b4aa40b4aa34b4a7f4b4a7e8b43a79b435e1b3f256b3f00ab3a742b3a4f6b31384b312c0b311fcb30fb0b16f56b16dceb10588b104c4b10115b0fc7daef6c9aef47dae770cae7648ae5b8bae5a03ad7a72ad78eaacdb1cacd748abba85abb5edab18efab151baa5d60aa598caa1312aa118faa10cb
theorem h2646_4 : d2646.checked b2646_4=true := by decide +kernel

def b2646_5 : List Nat := wordBlock 24 60 0xc6fc73c6f7dbc62093c61cbfc4bef2c4bbe2c40363c40053c3e651c3e4c9c3dd10c3d93cc3b852c3b542c2e4e6c2e29abf6213bf614fbef18abef0c6be9745be95bdbe94f9be9435bd9e56bd9c0abd90a9bd8d99bd54d3bd540fbc894dbc8579bbd884bbd638bb8e35bb899dba40feba403ab94ff0b94c1cb7c346b7c33ab7c282b7c276b72ba5b72959b6bb23b6b8d7b62699b625d5b6250eb622c2b5ff84b5fd38b589cfb58847b5327fb520b9b51ff2b51f2e ++
      wordBlock 24 4 0xc80249c800c1c7fffdc7ff39
theorem h2646_5 : d2646.checked b2646_5=true := by decide +kernel

def bad2646 : List Nat := ((b2646_0 ++ (b2646_1 ++ b2646_2)) ++ (b2646_3 ++ (b2646_4 ++ b2646_5)))
theorem ok2646 : d2646.checked bad2646=true :=
  (PointBits.Chart.checked_append _ (PointBits.Chart.checked_append _ h2646_0 (PointBits.Chart.checked_append _ h2646_1 h2646_2)) (PointBits.Chart.checked_append _ h2646_3 (PointBits.Chart.checked_append _ h2646_4 h2646_5)))

def codes2678 : Array Nat := (wordBlock 8 60 0xc10000000000000000000000c1000000c100000000000000000000000000c1000000c10000000000000000000000c1000000c1000000000000000000 ++
      wordBlock 8 4 0xc1000000).toArray
def d2678 : Chart :=
  let commands : Array Action := #[.empty, .directed .zero (.low 4)]
  ⟨[.tip,.tip,.run,.mark,.run,.mark],[2,14,49,14,49,14],(wordBlock 1 60 0x800880022002200 ++
      wordBlock 1 4 0x8).toArray.map (fun i => commands[i]!)⟩

def b2678_0 : List Nat := wordBlock 24 9 0xba557eb8de44abf8f5a899f1a3537aa16ba9966e248dc8a97d844f
theorem h2678_0 : d2678.checked b2678_0=true := by decide +kernel

def bad2678 : List Nat := b2678_0
theorem ok2678 : d2678.checked bad2678=true :=
  h2678_0

def codes2680 : Array Nat := (wordBlock 8 60 0xc100000000000000c100000000000000c100000000000000c10000000000000000000000000000000000000000000000000000000000000000000000 ++
      wordBlock 8 4 0x0).toArray
def d2680 : Chart :=
  let commands : Array Action := #[.empty, .directed .zero (.low 4)]
  ⟨[.tip,.tip,.mark,.run,.run,.mark],[2,14,14,49,49,14],(wordBlock 1 60 0x808080800000000 ++
      wordBlock 1 4 0x0).toArray.map (fun i => commands[i]!)⟩

def b2680_0 : List Nat := wordBlock 24 3 0xc4371fbbb47aadc304
theorem h2680_0 : d2680.checked b2680_0=true := by decide +kernel

def bad2680 : List Nat := b2680_0
theorem ok2680 : d2680.checked bad2680=true :=
  h2680_0

def codes2684 : Array Nat := (wordBlock 8 60 0xc100c100c100c1000000000000000000c100c100c100c100c1000000c1000000c1000000c1000000c1000000c1000000c1000000c1000000 ++
      wordBlock 8 4 0x0).toArray
def d2684 : Chart :=
  let commands : Array Action := #[.empty, .directed .zero (.low 4)]
  ⟨[.tip,.tip,.run,.mark,.run,.mark],[2,14,49,14,49,14],(wordBlock 1 60 0xaa00aa88888888 ++
      wordBlock 1 4 0x0).toArray.map (fun i => commands[i]!)⟩

def b2684_0 : List Nat := wordBlock 24 36 0xc69cacc62c20bc0768bbe1e4ba8044b8d0bcb784a9b69b52b62d72b607eeaeff59aeb451abe8c9aabf44aa5427a932cca6ed40a67cb4a4e014a42734a3a914a3006ca244d8a163c49d841f9d39179ce8db9c52cb9b97379abe1e9a989a99442b981ad681df32733d0e6bebcb
theorem h2684_0 : d2684.checked b2684_0=true := by decide +kernel

def bad2684 : List Nat := b2684_0
theorem ok2684 : d2684.checked bad2684=true :=
  h2684_0

def codes2686 : Array Nat := (wordBlock 8 60 0xc10000000000c100c100c100c100c100c100c100c100c100c100c10000000000c10000000000c100c100c100c100c100c100c100c100c100 ++
      wordBlock 8 60 0xc100c1000000c1000000c1000000000000000000000000000000000000000000c100c1000000c1000000c1000000c100c100 ++
      wordBlock 8 8 0x0).toArray
def d2686 : Chart :=
  let commands : Array Action := #[.empty, .directed .zero (.low 5)]
  ⟨[.tip,.tip,.mark,.mark,.mark,.run,.mark],[2,14,14,14,14,49,14],(wordBlock 1 60 0x82aaaaa082aaaa ++
      wordBlock 1 60 0x288800002888a ++
      wordBlock 1 8 0x0).toArray.map (fun i => commands[i]!)⟩

def b2686_0 : List Nat := wordBlock 26 60 0x9deb26e7551d59cd07be7306fb9c68a2a6f6d039bd892e6d82be9b4335a646f85991ad0660523c981468a5e4d2d97912965aa87e9690062507e8e93fa1d24d6d8b90ccdea40e06f8f140fa3b7f108d59416353f748c125022a1ee4899ff321f26af8761d261d69a987586f216767c800e099ffed127fa6301fdeaa07dbd1f5f0b7817aaca39e80f5078cd075e002ba77fd57ddf84aa71530c1c25b147041b59c0cbf1702eed5a2386a687c0a9a1c2a96846731a0d42c682c4ad9bd33c66024f196240b ++
      wordBlock 26 40 0xb0151bec0546cb013c3abe4491aed591ebb0ddfaec3772b60fb6ad398f2b3b49aac339beae05a3ab4b252ac4372aaa9062a613c0a950af2a398bda8cb5ee9a1241a655aa698eb63a638d0696fb8da5accbe937a04a4957aa8f8a70a3c87ba8e3374a2fa25a8b6aa4a1b7eb28691cea013322801f389ec8e6a7a95ac9ea41727a4280
theorem h2686_0 : d2686.checked b2686_0=true := by decide +kernel

def b2686_1 : List Nat := wordBlock 26 60 0xc585c071616fbc583c43160c46c47dd330fea17c365c730c3ae4c2e27870b89dbc2c5057072466c1b0503069bbcc1816b305e028bf47fc2fcd4e8beea322fb5dc0be8fc0efa39d1be60dbef980f1be603b2f97e3dbd341def33103bc504b2f0d0a3bc2d806f0b5fcbb49aeeeab65aba26efae30a26b8656aae0e77cb8145b2df85c4b72f3eadc9f9db5fbc9ad6982bb5a554ad677fdb4b230ed2380eb2d7e26cb31fbb2c5206caeefdb2a8fd6c59859b140926c4b741b1084c6c0ca60b02fe6ac059d4 ++
      wordBlock 26 11 0x31f9840c7dcaf31edcacc7adca31dbdf2c758b5b1d27e2c73736b1c46cac5bc0a316ed5e
theorem h2686_1 : d2686.checked b2686_1=true := by decide +kernel

def bad2686 : List Nat := (b2686_0 ++ b2686_1)
theorem ok2686 : d2686.checked bad2686=true :=
  (PointBits.Chart.checked_append _ h2686_0 h2686_1)

def codes2688 : Array Nat := (wordBlock 8 60 0xc1000000c10000000000000000000000c1000000c100c1000065c1000065c100c100c100c100c1000065c1000065c100c100c100c100 ++
      wordBlock 8 4 0x0).toArray
def d2688 : Chart :=
  let commands : Array Action := #[.empty, .directed .zero (.low 4), .directed (.high 2) (.low 2)]
  ⟨[.tip,.tip,.run,.mark,.run,.mark],[2,14,49,14,49,14],(wordBlock 2 60 0x404000004044242444442424444 ++
      wordBlock 2 4 0x0).toArray.map (fun i => commands[i]!)⟩

def b2688_0 : List Nat := wordBlock 24 27 0xc4446cbf6644ba480fb94eacb62ac4b41d8cad8831abadd4a889d5a684bea57e22a34b6ca23f7ca146469e250c9af11598de5897d5279450b289a0e986b7e07c75ce79371f6f62bd1de1db129c2c0957a8
theorem h2688_0 : d2688.checked b2688_0=true := by decide +kernel

def bad2688 : List Nat := b2688_0
theorem ok2688 : d2688.checked bad2688=true :=
  h2688_0

def codes2692 : Array Nat := (wordBlock 8 60 0xc100000000000000c100000000000000c100000000000000c100c100c1000000c100c100c1000000c100c100c1000000c100c100c1000000 ++
      wordBlock 8 4 0xc1000000).toArray
def d2692 : Chart :=
  let commands : Array Action := #[.empty, .directed .zero (.low 4)]
  ⟨[.tip,.tip,.mark,.run,.run,.mark],[2,14,14,49,49,14],(wordBlock 1 60 0x808080a8a8a8a8 ++
      wordBlock 1 4 0x8).toArray.map (fun i => commands[i]!)⟩

def b2692_0 : List Nat := wordBlock 24 60 0xaab1f1a92811a497c0a45f50a39930a34b6ca3059ea2fdb0a2073f9db1ad9d697b9ceb8b9cd0af9cab0f9c556e9be4ef9bd21f9ba7249b5c469b46c59b23d69a5b0599bcdb99169e9893509832f197ca7f96ae6396a905968365942b4093aab18f0cf28edf3e8ed4828d701a8c6efc87636d8745e1872dac8720417ffa307fb1db7faf2c7f9c5c7de4c977fd9a77eaca77e81b77ca88704eb77046aa703689700e3a689a766895186887a6687f99685ca86859f9 ++
      wordBlock 24 24 0xc661bac60126c5d911c5b371bf992bbf5bb3bec049be87d9ba905aba6abab9f4d3b9c4c1b81d5ab817f0b756ecb27902b1fdb0b06920b05650ac3931ac20f7ab14faab1276aac4c1
theorem h2692_0 : d2692.checked b2692_0=true := by decide +kernel

def bad2692 : List Nat := b2692_0
theorem ok2692 : d2692.checked bad2692=true :=
  h2692_0

def codes2694 : Array Nat := (wordBlock 8 60 0xc100c100c1000000c100c100c1000000c100c100c1000000c100c100c100c100c100c100c100c100c100c100c100c100c100c100c100c100c100c100 ++
      wordBlock 8 4 0xc1000000).toArray
def d2694 : Chart :=
  let commands : Array Action := #[.empty, .directed .zero (.low 4)]
  ⟨[.tip,.tip,.mark,.run,.run,.mark],[2,14,14,49,49,14],(wordBlock 1 60 0xa8a8a8aaaaaaaaa ++
      wordBlock 1 4 0x8).toArray.map (fun i => commands[i]!)⟩

def b2694_0 : List Nat := wordBlock 24 60 0x99169e99169c9893509832f69832f59832f19832f0980d56980d5097ca8597ca8197ca7f97ca7b97b7b597b7ab95bd479478e08e8f038cea3d8760bf861c5883b41e83a15c82a82c82a82982a82682a823825577823faf822cdf7eee147e8db577bfd0775f717567b8752f48746924741e1c73e33273e32d73e32a73e32873798471d5f370312d6e010d6e01076e01026e01016dcc2f6d1d586cf7b86c81cf6c5c4b66b00666a92265e71865db9c6540c9653301 ++
      wordBlock 24 40 0xb1f5beaf6289ae77cdae77caadd07ead5ff2ad47b7ad34f5acd4b2ab4813aaaf42aa03b1aa03aca8a4c3a79b78a6c33fa68f80a49fc6a2d568a2750fa27509a092fe9ffa079f7ec69ef8ca9ceb8b9cd8c99cd0af9be4ef9bdf6a9ba7249b46c59b23d69b21419a5b0599bcdb994f11994f0c9916a199169f
theorem h2694_0 : d2694.checked b2694_0=true := by decide +kernel

def b2694_1 : List Nat := wordBlock 24 32 0xc8f246c65c62c65c5dc451b8c3f3eec3cbdcc32dcac30846c28c7bc28c75c24750c12321bf8e7bbf8e78be0491bd3900bcedf8bc06d1bc06ccbb7989bb4143bafb79ba781eb9a49eb9a49bb7ffd5b6a7b8b65050b5cfb5b45083b2765db27657
theorem h2694_1 : d2694.checked b2694_1=true := by decide +kernel

def bad2694 : List Nat := (b2694_0 ++ b2694_1)
theorem ok2694 : d2694.checked bad2694=true :=
  (PointBits.Chart.checked_append _ h2694_0 h2694_1)

def codes2702 : Array Nat := (wordBlock 8 60 0xc165c100c165c1000000000000000000c165c100c165c100c1000000c10000000000c1000000c100c1000000c10000000000c1000000c100 ++
      wordBlock 8 4 0x0).toArray
def d2702 : Chart :=
  let commands : Array Action := #[.empty, .directed .zero (.low 4), .directed (.high 2) (.low 2)]
  ⟨[.tip,.tip,.run,.mark,.run,.mark],[2,14,49,14,49,14],(wordBlock 2 60 0x6464000064644040040440400404 ++
      wordBlock 2 4 0x0).toArray.map (fun i => commands[i]!)⟩

def b2702_0 : List Nat := wordBlock 24 30 0xb8e282b7cfa3b5e7efac043da7d11ea659f6a2ad3ca1717e9f4e609d8c499d494b9c85939c17b59b3c139a35849a0aa4990408986b2385f42183e9ca83e9c47547827438c87438be7000fb7000ef6ce7ce5f696f5a4b1f48e03b
theorem h2702_0 : d2702.checked b2702_0=true := by decide +kernel

def bad2702 : List Nat := b2702_0
theorem ok2702 : d2702.checked bad2702=true :=
  h2702_0

end Seven.GateBits.Sparsebeta1betaPlan141
