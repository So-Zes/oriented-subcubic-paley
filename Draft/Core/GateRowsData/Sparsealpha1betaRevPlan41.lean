module

public import Draft.Core.GatePointBits
public import Draft.Core.GateChunkBits

@[expose] public section

/-! # Single-request tests for the signed exterior colours -/

namespace Seven.GateBits.Sparsealpha1betaRevPlan41

open GateTable PointBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def codes1351 : Array Nat := (wordBlock 8 60 0xc10dc165c165c165c165c165c10dc165c10dc165c165c165c165c165c100c100c100c100c100c100c100c100c100c100c100c100c100c100c100c100 ++
      wordBlock 8 4 0xc10dc165).toArray
def d1351 : Chart :=
  let commands : Array Action := #[.empty, .directed .zero (.low 4), .directed (.high 2) (.low 2), .directed (.low 4) .zero]
  ⟨[.tip,.mark,.run,.mark,.run,.mark],[2,14,49,14,49,14],(wordBlock 2 60 0x766666767666664444444444444444 ++
      wordBlock 2 4 0x76).toArray.map (fun i => commands[i]!)⟩

def b1351_0 : List Nat := wordBlock 24 60 0xa5ac8ea5ad52a5ef8ca5f050a5f796a5f85aaf8fe5b2c96ab2ec40ade1a7ade2cdaff9b0affa74afeedfaff005b30d84b30e48b35cccb3f890b3f9b6b408a4b409cab854e8b8554ab856a9b857cfb43c39b43d5fb47930b47a56bdec6dbe0739c06a4fbe9cb8be9d1abf9d24bf9de8c0a9f0c0aa52c0a3c0c0a484bec2cdc85436c79337c79893c7b8bbc4e488c4e4eac7fa1dc7fb43c900b9c901dfc8fef8c8ff5a973f809740a69793049793c897b2a197b303 ++
      wordBlock 24 40 0x906584906a1c906ae09072269072ea906cca906d8e67c13d6afac26505466505a8650d50650db26a3f1f654a05654b2b65576b655891656cf4656db8657d08657dcc9f3cde9f3da29f430e9f43709e3c729e3cd49ec8c79ec9299ee0e59ee1479eee4b9eeeada799d7a79afda7a4a8a7a56ca59770a59834
theorem h1351_0 : d1351.checked b1351_0=true := by decide +kernel

def b1351_1 : List Nat := wordBlock 24 60 0x7d7ec47d8e767d8ed87e156f7e15d17e1d797e1ddb7af9917af9f37afc3f7afca17b09a57b0a077b06f77b075985b40085c16687bfb687be8a87be9087b4fe87b3d287b3d887cfca87ce9e87cea487d7d487d6a887d6ae8208388208fc855f5c856020857a28857aec8dbc558dbd7b8dd7218dd8478e116a8e12908e1ed08e1ff688e2f888e41e88edb088eed688fdc488feea88f30c88f432965f2c965ff0967f549680189689ba968a7e9699ce969a929064c0 ++
      wordBlock 24 40 0x6c2b0e6d5afd6d75c9717262717011717016716fb4716d63716d68718fdc718d8b718d9071928a71903971903e6cc3516cc4776cd3656cd48b75273d75375176251576232176232b761fb9761dc5761dcf763a8576389176389b763fe1763ded763df773cb4d73cbaf74fe7a74fedc750be0750c427d7e62
theorem h1351_1 : d1351.checked b1351_1=true := by decide +kernel

def b1351_2 : List Nat := wordBlock 23 60 0x75040af66a65ece10bdaaad7b586b08421e107e1c31723862cbf0a799614f63c1afe783609306f5360ded7c2bf5c85804129b46a5365c4b6f7596dbdb2dceda5b9aa51b745a36b7b4f11f69e17ad1df82a3c08d446f9288e545123eea249654c959699376d811d7b0209f70a3f6e141cdc2c47b8557f89c33713804e47e05c8fa8392164324297356e256adac2de0ba1bc143388543710776c9694592cc6b25d9b64b826c98771930bd6c29e8 ++
      wordBlock 23 40 0x4c527e98ce55319fba636434c6d4a916be5232d8a475c548d61aa6bc294d75429bf1e537d78a03f35408aab191f36320d6c6b2fd8d59bacb88859735cb30d01662332cc89c599384b34d5166a3d2bdd7457c5a0afab695f2bf2d34905a6aa8eadb91d5b413dcab87b94acf86ce5f0e60ba81a3
theorem h1351_2 : d1351.checked b1351_2=true := by decide +kernel

def b1351_3 : List Nat := wordBlock 22 60 0x425d9d0a903429ded135ee44d63113df844f6590726d41cfd507fd342056d27cf749f9fd285014a1a2528d0b4a3a4d295154a5a758d28f63472d8dff5637cc59f36d67d55d9f8c967eacda0e3968408da13956855fd6720f59d2f56822359fdd569a4f5a6ac612f2284bb0213c8884f09a152778546ce1628b85871ddc8937723d5dcb41772e8ddd5f977596ddd8a77764260e47183934e0ec7b83b3766262f989a46628dd ++
      wordBlock 22 21 0x8d95b23625c8e16523828491fa324786c92d0924ae04843f22112d88540621532893fd625026894d3c2538009554625582895aa2256d99098ef
theorem h1351_3 : d1351.checked b1351_3=true := by decide +kernel

def bad1351 : List Nat := ((b1351_0 ++ b1351_1) ++ (b1351_2 ++ b1351_3))
theorem ok1351 : d1351.checked bad1351=true :=
  (PointBits.Chart.checked_append _ (PointBits.Chart.checked_append _ h1351_0 h1351_1) (PointBits.Chart.checked_append _ h1351_2 h1351_3))

def codes1359 : Array Nat := (wordBlock 8 60 0xc10fc1cbc10fc10fc10fc10fc10fc1cbc10fc1cbc10fc10fc10fc10fc100c100c100c100c100c100c100c100c100c100c100c100c100c100c100c100 ++
      wordBlock 8 4 0xc10fc1cb).toArray
def d1359 : Chart :=
  let commands : Array Action := #[.empty, .directed .zero (.low 4), .directed (.low 5) .zero, .directed (.high 4) (.low 4)]
  ⟨[.tip,.mark,.run,.mark,.run,.mark],[2,14,49,14,49,14],(wordBlock 2 60 0x676666676766664444444444444444 ++
      wordBlock 2 4 0x67).toArray.map (fun i => commands[i]!)⟩

def b1359_0 : List Nat := wordBlock 24 60 0x9c65249c62d8988b70987c26987cea9982509983769a90719b7f1c9b8f6f9b8fd19c8aa89c88579c88529c885a9c885c9d8c5498a1aa98a26e99a7d499a8fa9bb4f39bb5559cb02c9cadda9cade09db3049db1de98c72e98c7f299cd5899ce7e9acd599acb6f9bda779bdad99dd8889dd7589dd76297e61697e6da98ec4098ed6699ec4199ea4b99ea4c99ea5799ea519af95f9af9c19bf4989bf2439bf2469bf24c9bf2499cf7709cf6409cf6429cf64a9cf645 ++
      wordBlock 24 40 0xc7028397fd5b980b9a980c5e991ec39911c49912ea9a11c59a0fd19a0fce9a0fd79a0fdb9b1ee39b1f459c17cb9d3bf098311e9831e2992eb999374899386e9a35559b4c059b44679b44c99c581b9d42789d414c9d41469d41519d41529856a2985766995ccc995df29a5ccd9a5ad79a5ae39b69eb9b6a4d
theorem h1359_0 : d1359.checked b1359_0=true := by decide +kernel

def b1359_1 : List Nat := wordBlock 24 60 0xbf9b4abf9bacc1b8e8c1b69cbca79ebca800bdc1abbea801bb9bf8bb99a6bb99acbcd087bce093bdc6e9c3307cc51adcc51adfc734bec73520c72a58c72807c72808c7280cc7280dc35600c442d3c443f9c37b84c672e1c67407c7730fc255ecc254bcc254c6c3a108c696a4c69706c3c68cc7be13c7be19c7e090c7de44c3ec10c3ec13c4d8e3c4da09c5fa74c5f94ec6e1acc6e20ec7e397c7e398c7e399c7e39bc7e39ec7e3a1c7e3a3c7e39dc2f030c30af8 ++
      wordBlock 24 40 0xb78724ba9136ba91fab4691cb46a42b4698eb46a52bbe5dabbe69ebd0617bd2b9bbe15e8be16acbe13e5be11f1be11f3be11f6be11fbc125dfc125e5bd511fbe3774be3779be5435be524bbd76a3bf75c6bf7628bc7beabc7caebd9c27bd9c2dbe827cbe827dbe827ebe8280be8282be8283be8286be8281
theorem h1359_1 : d1359.checked b1359_1=true := by decide +kernel

def b1359_2 : List Nat := wordBlock 24 60 0xb2eef2b2eef3b2eeefb121d9b20da8b20dadb31ad1b31bf7b3159eb3146fb31472b31475b31478af2350af2414b1475db339f6ad1ecdad1cd7ad1ce3b16ce1b35f78b35f7bb3837cb38256b07e6cb08bc9b27e62b8dd92b8ddf4b3ad88b3aeaeb3be0eb3bed2b5ee55b5ef7bb50b53b50969b716a0b6395db63a83b73e0fb73c19b73c18b73c24b73c25b41e14b41f3aba6cd8ba6d3ab44398b444beb4440ab444ceb57c08b57c6ab5803eb58102b78049b7816f ++
      wordBlock 24 40 0xaabe9caaca10a5a3f9a5a45ba5a484a5a548abef3babf061a5ca08a5cacca5d187a5d1e9aa10d0aa0e84ab1523a9291da92a43a61485a614e7a61510a615d4ad915cad9220b0b14daebab5aebbdbb0d6d1addc64addd28aee039aee15fb0fc55b0fc5ab204e5b202fbb2eee9b2eeecb2eeedb2eeeeb2eef1
theorem h1359_2 : d1359.checked b1359_2=true := by decide +kernel

def b1359_3 : List Nat := wordBlock 24 60 0x91c48e91be6e91bf32a2497ca249dea45094a44f64a44f62a44f6ca44f6e9e25519e25b3a16790a168549e4ad59e4b379e58549e597aa39242a393069e70599e70bb9e70729e7198a2ba08a2ba6aa0cc24a0cce8a0d618a0d73ea3dc86a3ddaca4e573a4ea16a4ea789ebb619ebbc39ebb7a9ebca0a0f1b8a0f092a50b00a65dbca65e80a68340a68404aaa6e0aaa48eaaa48aaaa494aaa497a57f00a57fc4a8b7cda8b82fa9c489a9c5afa9c673a9c6d5aabdd8 ++
      wordBlock 24 40 0x8c12be8a65ac8a64868a6aa68a6b6a8c77de8c78a28d6e668d6f2a8c8cdc8c8e028c97948c98ba8ca7a88ca8ce8c9cf08c9e169226659226c7943a81943897943ba7943c099542439542a592520992532f9046bb90471d9485b2948614948c96948d5a9593329593f691b66491b72891bbc091bc8491c3ca
theorem h1359_3 : d1359.checked b1359_3=true := by decide +kernel

def b1359_4 : List Nat := wordBlock 24 60 0x74ad4274ae0675c08075c1a67b6da87b6e6c7a71007a72267bdac27bdbe87ce5f67ce3aa7ceec47cefea810934810a5a7d0a3b7d0b617d16dd7d173f81314d8131af7b1f157b1f777b21c37b22257b2f297b2f8b7b2c7b7b2cdd837f8f837fad837fb38393f7849a93816bf383b42e85c13986cd4f81a6f683caa183cbc785df1f85df8185428d8540a38540c68540cb85360e8550da8558e48cbeb08cbf1288a87688a93a89f51089f5d48a04608a05868c1198 ++
      wordBlock 24 40 0x386e56386ef170209b7020a07020c870366d7243a56c0be96d75d86f7ad970899d6c6f2d729c31729c34729d6c729c4672998372b9ab72bc596db1966db25a70b67c70b6de7430b575376f79549c732a19787b61787b67787dd0787b847876057890d178962d74887d74888c74888f74a41c78be8c737d58
theorem h1359_4 : d1359.checked b1359_4=true := by decide +kernel

def b1359_5 : List Nat := wordBlock 23 60 0xb68cbb5c4aa6b88f2d84981b0917b693d2ed26e1da5657b4afbf7a3d2af48075f95e6bf2d55824d4b0497860ac96c15ab57ad226f5a75dff102bfe38d879e670f4c1ddcd34bb99a5889fa7114e9e33719c66cab81446f0289ae05197c6b93b8d6f66f2f73de68a0bcd07d7dc18afb8935f7517bee8a6d63739ac6b638c4f7718866d75255ae986b804a3700636e09b75c130cb94fd0729edcd59025ab140b564226ed692ddaa15bb5acb86eb8 ++
      wordBlock 23 40 0xabff9b3eee667de5f4fc22b9f814743ca0687a35d1fcfca3fb814c03e2980add623c9ac4aa3446e7e88e00d542b1aa88735db6a2bb767589427b12b5f6a857ed5173dc9ee5b93c4372eff6e5ec2d9b131b35f53637c1ec7078d9fc39b3f5636c470ed89d6db13d4ae130d6064a2c0d275b44d5
theorem h1359_5 : d1359.checked b1359_5=true := by decide +kernel

def b1359_6 : List Nat := wordBlock 23 60 0x9839d530784252036ca40cf92aa6f25507a4aaa24e67629cce012170764bccbc979f9991ad73237366c3b2cd85dd9b38233671ce4d392c9a7879547272a8fd644b4ac8950d9dafdd3b5e32471c3c8e3e991cbbd2395f25fc0fcbf697a282d14508b28a091d14185aad06b55a6f68b353d16709ab1b73563d0694829d28ecbab667b56d3168d8fa51b2b8a3635f46c84695aebd2b44fa56ca7576266aed41d5d8c1abb493475de28ec1e55fe45 ++
      wordBlock 23 40 0x83f6a307ebea0fe1044190a88339d10631620c93c61d918c399b187c9a11039c220d5887d1d10fd4a29e6dc53d3d8c864b1912aa122fbc24659848c05091ca2232094464d689132d12296a3470ec68d598521ff0a45862578d44afde831a070637120c7f3c18f23835fe506c4621e70143cec6
theorem h1359_6 : d1359.checked b1359_6=true := by decide +kernel

def b1359_7 : List Nat := wordBlock 23 60 0xda80a1b519c0ec3e81d8df07a2120f3e0428cd2851b2d0c0652180995edffabdc1df7b803af70695f677ebecf5f7d9e10fb40b9fe3ee3fc77a7f91b6f795e5ef3b1bde5a17bce52fbd205f7a71be0b257c195afc6815f8d33b9e87373d1aee7cd19cf9723e30817c64d6fcfe25f9ff5bc43de788a08f958b5f2bdabf650d7ecadf01789602f75bf8a917f15e7020dc2041873d9a717b38b6faa5e5f54edc1d57683ad390fce1a1fa2541faef ++
      wordBlock 23 40 0x39a4167349b53d01fa79eb753697aa6d47d407d2a8118f61258ac248058d332b1a7ed5a6896b4d2b419d20033b6606a6440d4f982b02d05611e0cadc4195e981be7c837e810af99615f94c33a0b8674790d219a1a495414bc70298520d31741a61601dc1383b8890b6f2e16e6042e6b485cdcb
theorem h1359_7 : d1359.checked b1359_7=true := by decide +kernel

def b1359_8 : List Nat := wordBlock 21 52 0x5cc0b2e636974af8ba6405d6c32eb929765c4bb3a63d19c1e8d51ab240d58be6ba8935d758e9ad474e2e7ff99c002ee00e7b008c5807a3c0433e02ea3018d97a1c8bd0eee707eb383319c9d3ce54bdce536e7423c6ef7637acb7c111be026b4d2d5a6e03de967ef515f7bb0fbdf0fe0433f027bf8263fc14a7b00e3d807ffec9eff5ed7fcbbffe641
theorem h1359_8 : d1359.checked b1359_8=true := by decide +kernel

def bad1359 : List Nat := (((b1359_0 ++ b1359_1) ++ (b1359_2 ++ b1359_3)) ++ ((b1359_4 ++ b1359_5) ++ (b1359_6 ++ (b1359_7 ++ b1359_8))))
theorem ok1359 : d1359.checked bad1359=true :=
  (PointBits.Chart.checked_append _ (PointBits.Chart.checked_append _ (PointBits.Chart.checked_append _ h1359_0 h1359_1) (PointBits.Chart.checked_append _ h1359_2 h1359_3)) (PointBits.Chart.checked_append _ (PointBits.Chart.checked_append _ h1359_4 h1359_5) (PointBits.Chart.checked_append _ h1359_6 (PointBits.Chart.checked_append _ h1359_7 h1359_8))))

def codes1553 : Array Nat := (wordBlock 7 60 0x10c043000000000000000000000010c043000000000000000000000010c043000000000000000000000010c04300000000000000 ++
      wordBlock 7 4 0x0).toArray
def d1553 : Chart :=
  let commands : Array Action := #[.empty, .directed (.high 1) (.low 1)]
  ⟨[.tip,.run,.mark,.mark,.mark,.run],[2,49,14,14,14,49],(wordBlock 1 60 0x500050005000500 ++
      wordBlock 1 4 0x0).toArray.map (fun i => commands[i]!)⟩

def b1553_0 : List Nat := wordBlock 23 6 0x2764724ecdc1c2dc2b85bef1bf7adb7f8e4
theorem h1553_0 : d1553.checked b1553_0=true := by decide +kernel

def bad1553 : List Nat := b1553_0
theorem ok1553 : d1553.checked bad1553=true :=
  h1553_0

def codes1555 : Array Nat := (wordBlock 7 60 0x4700000000000000000000000000000194000019400000000470000047000000000000000000000000000001940000194000 ++
      wordBlock 7 4 0x47).toArray
def d1555 : Chart :=
  let commands : Array Action := #[.empty, .directed (.high 2) (.low 2), .directed (.low 2) (.high 2)]
  ⟨[.tip,.mark,.run,.mark,.mark,.run],[2,14,49,14,14,49],(wordBlock 2 60 0x20000000010100202000000001010 ++
      wordBlock 2 4 0x2).toArray.map (fun i => commands[i]!)⟩

def b1555_0 : List Nat := wordBlock 23 9 0x86e841128104323bc889fba10d3942fb8af5bf163ca70d49ced
theorem h1555_0 : d1555.checked b1555_0=true := by decide +kernel

def bad1555 : List Nat := b1555_0
theorem ok1555 : d1555.checked bad1555=true :=
  h1555_0

def codes1561 : Array Nat := (wordBlock 8 60 0x8700000000000000870000000000000000008700000000000000870000000000870000000000000087000000000000000000870000000000000087 ++
      wordBlock 8 4 0x0).toArray
def d1561 : Chart :=
  let commands : Array Action := #[.directed (.high 3) (.low 3), .empty]
  ⟨[.tip,.mark,.mark,.run,.mark,.run],[2,14,14,49,14,49],(wordBlock 1 60 0xbfbfefefbfbfefe ++
      wordBlock 1 4 0xf).toArray.map (fun i => commands[i]!)⟩

def b1561_0 : List Nat := wordBlock 23 9 0x1914d9323a8296b4192dd4dae0d1f5c1e14f2caa61c466509ddc
theorem h1561_0 : d1561.checked b1561_0=true := by decide +kernel

def bad1561 : List Nat := b1561_0
theorem ok1561 : d1561.checked bad1561=true :=
  h1561_0

def codes1563 : Array Nat := (wordBlock 6 32 0x25025025025000000000000025025025025).toArray
def d1563 : Chart :=
  let commands : Array Action := #[.directed (.low 1) (.high 1), .empty]
  ⟨[.tip,.run,.run,.mark,.run],[2,49,49,14,49],(wordBlock 1 32 0xffaaffaa).toArray.map (fun i => commands[i]!)⟩

def b1563_0 : List Nat := wordBlock 18 3 0x88f7446f610b8
theorem h1563_0 : d1563.checked b1563_0=true := by decide +kernel

def bad1563 : List Nat := b1563_0
theorem ok1563 : d1563.checked bad1563=true :=
  h1563_0

def codes1568 : Array Nat := (wordBlock 7 32 0x10c0430000000010c043002c00b010c0430000000010c043002c00b).toArray
def d1568 : Chart :=
  let commands : Array Action := #[.directed (.high 4) .zero, .empty, .directed (.high 1) (.low 1)]
  ⟨[.tip,.run,.mark,.mark,.run],[2,49,14,14,49],(wordBlock 2 32 0x6655664466556644).toArray.map (fun i => commands[i]!)⟩

def b1568_0 : List Nat := wordBlock 19 12 0x2f41d6a27ad249073729c339c0b637b6f0c72c5e83903b7e040f0e6e4
theorem h1568_0 : d1568.checked b1568_0=true := by decide +kernel

def bad1568 : List Nat := b1568_0
theorem ok1568 : d1568.checked bad1568=true :=
  h1568_0

def codes1570 : Array Nat := (wordBlock 4 60 0xb0000000000000000000000000000000b00 ++
      wordBlock 4 4 0x0).toArray
def d1570 : Chart :=
  let commands : Array Action := #[.empty, .directed (.high 5) .zero]
  ⟨[.tip,.mark,.mark,.mark,.mark,.run],[2,14,14,14,14,49],(wordBlock 1 60 0x400000004 ++
      wordBlock 1 4 0x0).toArray.map (fun i => commands[i]!)⟩

def b1570_0 : List Nat := wordBlock 21 3 0x4248aa58f9973310
theorem h1570_0 : d1570.checked b1570_0=true := by decide +kernel

def bad1570 : List Nat := b1570_0
theorem ok1570 : d1570.checked bad1570=true :=
  h1570_0

def codes1571 : Array Nat := (wordBlock 7 60 0x10c0430000000003400d0000000003400d010c043003400d0000000010c0430000000003400d0000000003400d010c043003400d ++
      wordBlock 7 4 0x0).toArray
def d1571 : Chart :=
  let commands : Array Action := #[.directed (.high 5) .zero, .empty, .directed (.high 1) (.low 1)]
  ⟨[.tip,.run,.mark,.mark,.mark,.run],[2,49,14,14,14,49],(wordBlock 2 60 0x665544554466445566554455446644 ++
      wordBlock 2 4 0x55).toArray.map (fun i => commands[i]!)⟩

def b1571_0 : List Nat := wordBlock 23 48 0x2124547c5c71e1080028f3d253ec4849151f171c050a6129593452f2b9198c6403b709d70793ae4c6764284eceb79f42c53e8578b5ce9253ec484915023e770c6385274bfc88abc11177ab0a928615376c2da3985c39b0e82261d04235a884a564d14b34d37e0cd6fc56edfb8cdbfd683899b4713367198c60742790e962c3a13c87460fdd09e43a1c65
theorem h1571_0 : d1571.checked b1571_0=true := by decide +kernel

def bad1571 : List Nat := b1571_0
theorem ok1571 : d1571.checked bad1571=true :=
  h1571_0

end Seven.GateBits.Sparsealpha1betaRevPlan41
