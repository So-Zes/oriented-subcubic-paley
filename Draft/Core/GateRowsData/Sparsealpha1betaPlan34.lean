module

public import Draft.Core.GatePointBits
public import Draft.Core.GateChunkBits

@[expose] public section

/-! # Single-request tests for the signed exterior colours -/

namespace Seven.GateBits.Sparsealpha1betaPlan34

open GateTable PointBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def codes1351 : Array Nat := (wordBlock 8 60 0x650065006500650065006500650065006500650065006500650065a165a165a165a165a165a10ba165a10ba165a165a165a165a165a10ba165a10b ++
      wordBlock 8 4 0x650065).toArray
def d1351 : Chart :=
  let commands : Array Action := #[.directed (.high 4) .zero, .directed .zero (.high 4), .directed (.high 2) (.low 2), .empty]
  ⟨[.tip,.mark,.run,.mark,.run,.mark],[2,14,49,14,49,14],(wordBlock 2 60 0xeeeeeeeeeeeeee6666646466666464 ++
      wordBlock 2 4 0xee).toArray.map (fun i => commands[i]!)⟩

def b1351_0 : List Nat := wordBlock 22 60 0xa009ba8025298400a60fe697d4da5f51a8e2c76212cc880ae21b65986d8be1729a85c9fa16b5185ac9e1020e8407c9eeee46724b99c9046699619a62e645ed9917a86459259161f6296f58a5935a4a116925a54ba555268b473bcd10db64436a10db4c436cc10c2ae430a810b5c842d6b10057f322000b99e52a82bca934923c3d08f0e62246f48919321b0e486c0f216b9085ad610f98843e3808a2b82289204a28412893 ++
      wordBlock 22 40 0xee6acbb9572ee555bb8d68ee3533b8002edff9b915e9de766367998d9e62b65eccd97afb5b647d1cbf7472d3d14b57452abcdb93b36e32cd2de334b5cc8bdb322f50c8a64322982c521e31486ab492b6d249fb0f8e6c3e2bb07846c1e03a74c6e9d2f1a71e8a9c786a4303a90bf2
theorem h1351_0 : d1351.checked b1351_0=true := by decide +kernel

def b1351_1 : List Nat := wordBlock 23 60 0xa99e8d52fd02a5f9950b393a1670b42ae26855bdd0258da04aff408b7e81168d01579a02ad7401596802abcd78c89ad6c534c282698374d30689a512d34a1926942f4d208c9a40b534815268c414d18509a309527dd5a4fb9d48630a90c5dd2120fa424114734fd8e69a71c68c638d03c51c688a387d143c0a2876c44dec689bd3913503a269f244c3fa8987a112efc225de33ccf4e799e64f2bc99e57853bc3007785c8eecbb1dd9683b9ace ++
      wordBlock 23 40 0xc32f5985b29f0a8ede0dbfcc1b7e7836fbb065f460cbdfc197b582fa0b05f3ce0be74c177a982ef2f05de35e5c75bcb897793186f261bdd256fba2ab7742ad6e8551dd0a99b9fa9f73f4f6e7e99dcf545b9ea6773d4a6e77f4dcefd7b9df9b5d4f46ba9e1d70210ae04055bd2aab7a4e54cf54
theorem h1351_1 : d1351.checked b1351_1=true := by decide +kernel

def b1351_2 : List Nat := wordBlock 24 60 0x909e6990277990274190176590172d8e7aab8e7a658e55278e54e18a69698a695b8970338970258962cd8962bf89422a89420e861e6c861e1885fe7985fe4f85f8e885f8947df4797df44f7da9717da9477cead07ceab47ae5a27ae5867add987add7c7a9cad7a9c7575d7b775d78d75434d7543077541a775417d6d394d6d39076cee456cedff6ce70e6ce6ba652f4d652f0764dd0e64dcba64bd1b64bcf164993d6498f764979764976d6492066491b26197d6 ++
      wordBlock 24 40 0xac24cbac1a21ac1a13ac1773ac1765a965bba95b03a94aefa942e5a89eaca89e58a88e98a88e44a5b245a5b20da3605ba36031a3458fa34565a21122a210f8a2066aa20640a2010ea200e4a1f656a1f62ca0220ca01cb0a014a6a007409eccf69eccda96b5ba96b56696452e9644da9431d594319d909e77
theorem h1351_2 : d1351.checked b1351_2=true := by decide +kernel

def b1351_3 : List Nat := wordBlock 24 60 0xc1b5edc1a603c1a5d9bd9368bd9314bd8b5ebd8b0abb8d75bb8d3dbb800fbb7fd7bb451bbb44e3bb3d11bb3cd9bb3507bb34cfbb2cfdbb2cc5ba5bebba5ba5ba4e85ba4e3fb93bb5b93b6fb93659b93613b920e9b920a3b91b8db91b47b4abb1b4a903b49b9db48b89b485cbb485bdb1ffacb1ff58b1f246b1f1f2b0faebb0faa5b0ead7b0ea91ad5787ad5779ad54d9ad54cbad4a21ad4a13ad4773ad4765acdef1acdee3acd6e7acd6d9ac2787ac2779ac24d9 ++
      wordBlock 24 21 0xc5efa7c5ef61c5e79dc5e757c3e8d3c3e8a9c3db6dc3db43c2dc7cc2dc60c2cc68c2cc4cc2c1b0c2c194c2b44ac2b42ec2ac40c2ac24c2a6e4c2a6c8c1b617
theorem h1351_3 : d1351.checked b1351_3=true := by decide +kernel

def bad1351 : List Nat := ((b1351_0 ++ b1351_1) ++ (b1351_2 ++ b1351_3))
theorem ok1351 : d1351.checked bad1351=true :=
  (PointBits.Chart.checked_append _ (PointBits.Chart.checked_append _ h1351_0 h1351_1) (PointBits.Chart.checked_append _ h1351_2 h1351_3))

def codes1359 : Array Nat := (wordBlock 8 60 0xb000b000b000b000b000b000b000b000b000b000b000b000b000be10be10be10be10ba10be10ba10be10be10be10be10be10ba10be10ba10be10b ++
      wordBlock 8 4 0xb000b).toArray
def d1359 : Chart :=
  let commands : Array Action := #[.directed (.high 4) .zero, .directed .zero (.low 5), .directed .zero (.high 4), .empty]
  ⟨[.tip,.mark,.run,.mark,.run,.mark],[2,14,49,14,49,14],(wordBlock 2 60 0xcccccccccccccc4444848444448484 ++
      wordBlock 2 4 0xcc).toArray.map (fun i => commands[i]!)⟩

def b1359_0 : List Nat := wordBlock 19 60 0x90ced219a1fc023f5967eaf4f4211e82d3b62f74f40e18f5c317b7fda6ffa2dff3dbfe737fcc6b930bbbe9776f2c9e85937c9fe853fc9a793e4f26c9e4c12b17255f63d0bc7a108e1a61c3223723a6e404bc82978f729f2453d90a7ad0e1c21c34c2f2c05e430b281164e22c9c059328b2640e4d21c96c360306c010d7fc1afe035fa048f60919012318245f048bc ++
      wordBlock 19 40 0xf19b7ca6d784b57094edd2cbb916372176da29db42fb684f6d08eda0dd3423a680f49d2e5044c059d80acafc7fdddbcbbb2574deecef1d9375b26cf5c8f6b501569d0ad39f5a72eb4e54fc329f82d35c826b7b4ccf1999c333356466cc8ccb
theorem h1359_0 : d1359.checked b1359_0=true := by decide +kernel

def b1359_1 : List Nat := wordBlock 21 60 0x8781e43c0ba12aed0956882fc4417dea049c300d897c2113e1069f0828f2e5178f22bc1bb5c7438dff2a6ff9036f101b7864db48c6da41b6d209b68fcdb47d699c034a87da53eac2ce45ed94af6bfd74e96b6c265b5fc2dafb964c90ad5fa56af6287eb13342e99a0a4c65b2632a1232209190d487d7a43e1519c748ce02464612322d1126f68937a449bca24ddd126e889371449b7a24db905a7881274 ++
      wordBlock 21 40 0xba0945b69b2db4a16b55ab5a985ad3a2d699958670ac32a5517b687ea34377aa1baf50a02e84ff3427f7a13fa509fbe76d573b69e99c5acc857a642a53196598ca4c8c8663edb11f6ca8b60045af92256fb12b7788a13445096228491142288a1044507e228391141a
theorem h1359_1 : d1359.checked b1359_1=true := by decide +kernel

def b1359_2 : List Nat := wordBlock 22 60 0x8430b210c2b8430a2049bb80b10a02c368051460142780171a0059780165200591801639fa5b27e9659f431f7bfbe1ee2b97b8aa5ee29d78f20ddf85e77e151de87a77a109d434474d79dcf1c0704db1c135e6f5999bd63c6ecc79bb3026dfa75b7e736a805da9ffb6953d19716565c4ed94e7365398d94e5d65396194e57630a498c2685f83797e0d05eefd97bbcc5eee117bb685e2c7978b105dcca97730e5d258574937 ++
      wordBlock 22 40 0xa1c21a8630ca079b681e5fa074ea81d1e9cff9e73fbd9c5a7a716829bf4166fcf799ed7a67b509957265a08d96818e50a99942a2e5096694252a3daee8f6b4a35d8f8ac8f62b213895bce1cdb687366a1aba186adde1505785414a12ae584ab2610c358430ca10c318430c210c2d
theorem h1359_2 : d1359.checked b1359_2=true := by decide +kernel

def b1359_3 : List Nat := wordBlock 23 60 0x747750e8b979d172131c66a638cb8c603698c0563180a7630148c602898afa2b15f3761cba4c396d982c54b0589b606f80c0de597ce1c2f9c1c5ea41abd47fd7a8a62f51225d652cbaca216fe6f2dfcc25bbf00b77d596c78e2d8ef25acc7ab58e816b1c92d44d55a898eb510516a1f52cf5de59eb4cb17e61587472b0e72540fe4a81f594b4d72969a652d346a5a6814b4cea923d6524774a2d1f545a37a889815112aea1d0b543a0fa870a2 ++
      wordBlock 23 40 0x8ab3c10a834a1504d4288c285114d08f6ea11ecf423b0c8475e104d38a09a5c412a2a82540104685a08cf641120c8223c4f99335f325fbe14317c282af7fbe5eff75bdd9757bb2cef562e5eac47bc87d1790f86f01751e02e33bfdf477fbb0ef61c1dec2a3a492a74921ce90f39d21d93a3bc4
theorem h1359_3 : d1359.checked b1359_3=true := by decide +kernel

def b1359_4 : List Nat := wordBlock 23 60 0xb2755164ea32c7a8c58f4eeaa3b155475baa0f8a541eeaa4190148315a8f20451e3faa38da9471aaa8986251309aa1bcaf4378b686886d0d0ffa075fb40ebbe80004cffffb9ffab73ff5367f7facfefe79fbfc33f7f4e7673dcecdb59d9b5f3ae03674944ce17459b6cd535b22e6a072ccfad699827333043e62dc0cc5b73930f8b261ea64c34549868592fd0125d9da4b7364751368ea2511b22da3644d45b50a8b69dd16944a2d274455a0a ++
      wordBlock 23 40 0xc9a405934337187c1e30f7ec61cb58bdd5f15627e296dfc2a2f1843e8f070a7e070c3bf5fa77ebf42fd7d15faf6abf3f7f7e4966fc7d5df41d2be836d7bcfcaf79f25d3adfba292b71edd2e2ce3dab263b564bb6ac69ad58cc5aa4fdb539e76a5e5ed2096da40cab4818f688cd2cc692596244
theorem h1359_4 : d1359.checked b1359_4=true := by decide +kernel

def b1359_5 : List Nat := wordBlock 23 60 0xe8c973d031d7a0617f3b6b5e76cdfcdd2ff9ba4af36bbbe6d707cb794396f1a72b8cce57161ca22eb94433728334e50631c75bf78eb77f09b80e136c9c199c783315eff586dfea65bd14277a261ee226fdc4453b65f2f6cb84ed96fbda37a7b46e3765ff1ecb6d2d96cfdb24493648846c8b1fd915b3ad74935ae6869e7d7d3cf23a555f74aaa9e80687d00cbb9c0647380a5e5d8f2cbb13d94ec3729d71e53a4cc9e8b393d04f279fae4d256 ++
      wordBlock 23 40 0xf89d23f10bafe21617c3faff87f0bf053e7e0a59fbec3ef7d845ef241bde47bfb482df68febeb93afd726efa4191f482b3e7fd2bcff9078d7cff1af2fe2331fc4647f83f03f07d7be0d167c1a10f7a9fbef53a3db2eefb65baf59cc3eb3933d5e85fabce8f578aee9ef59d3b94ba77147464f1
theorem h1359_5 : d1359.checked b1359_5=true := by decide +kernel

def b1359_6 : List Nat := wordBlock 24 60 0x87f35087f326872c31872c238656db8656a486567a8595c285956e85679985506785505984dfdb84dfcd84b4df84b4b584b24d84b23f8441c18441b38425c38425b5836b45836b1b8281ee82819a823c93823c8582399482394081cbeb81cbc1810d4a810d2e810c93810c858069398069018005f78005e97f629d7f62657edd9b7edd717e5c017e5bc97df9767df95a7df8bf7df8b17dd6ff7dd6d57dd62f7d56897d56437d55657d552d7cf2da7cf2be7c4ec9 ++
      wordBlock 24 40 0x8e91318e90e08e90b68e35a88e358c8e34f18e34e38df2018df1bb8df1688d8aa38d8a958d2f0c8d2ef08d10db8d10cd8ceb018ceacc8c84078c83f98c83a88c837e8c28708c28548b21d48b21b88ade2d8adde78a76cf8a76c18a1b388a1b1c8990bd8990a4898f37898ef1896fd4896faa89149c891480
theorem h1359_6 : d1359.checked b1359_6=true := by decide +kernel

def b1359_7 : List Nat := wordBlock 24 60 0x9a17959a178799cc8d99cc7f9984179983ed984c45984c0d98316b983125965045964fff964f21964ee99622a996229b96224a962220960a3a9609e69608939549a995496395488595484d951c0d951bff9441e99441b194157194156393d84193d83193cf7493cf20933c71933c2b930ed5930ec79285cc9285a29234b192347992083992082b91ee4191ee2391019d91018f90e92e90e8da90289d9028578ffb018ffaf38f977c8f97528f3c448f3c288e913f ++
      wordBlock 24 40 0xac665bac664da8ec97a8ec6da899a1a89993a5b369a5b323a37ccda37c87a349f1a349b99ecc3f9ecc319d9e449d9e1a9d98cc9d98b09d4dc49d4da89d38549d38389c8c399c8c019c4e979c4e5f9c26499c263b9c1bad9c1b759bb1189bb0fc9b208e9b203a9a902b9a901d9a3fd59a3f8f9a3d199a3d0b
theorem h1359_7 : d1359.checked b1359_7=true := by decide +kernel

def b1359_8 : List Nat := wordBlock 24 52 0xc797b4c79798c78a4ec78a32c78244c78228c77ce8c77cccc6202ac61f66c22bcac22b76c210d4c210b8c1eb50c1eb34bec97bbec943bec171bec139beb967beb92fbeb15dbeb125bbdb8dbbda67bb1f89bb1f43bb0f83bb0f4bbac47bbac443ba51dcba51c0b9f18eb9f13ab4856cb48542b359abb3599db356fdb356efb34c45b34c37b34997b34989ae7f71ae7f0fad09b5ad098bacfc6bacfc5d
theorem h1359_8 : d1359.checked b1359_8=true := by decide +kernel

def bad1359 : List Nat := (((b1359_0 ++ b1359_1) ++ (b1359_2 ++ b1359_3)) ++ ((b1359_4 ++ b1359_5) ++ (b1359_6 ++ (b1359_7 ++ b1359_8))))
theorem ok1359 : d1359.checked bad1359=true :=
  (PointBits.Chart.checked_append _ (PointBits.Chart.checked_append _ (PointBits.Chart.checked_append _ h1359_0 h1359_1) (PointBits.Chart.checked_append _ h1359_2 h1359_3)) (PointBits.Chart.checked_append _ (PointBits.Chart.checked_append _ h1359_4 h1359_5) (PointBits.Chart.checked_append _ h1359_6 (PointBits.Chart.checked_append _ h1359_7 h1359_8))))

def codes1553 : Array Nat := (wordBlock 8 60 0xe100e100000000000000000000000000e100e100000000000000000000000000e100e100000000000000000000000000e100e10000000000 ++
      wordBlock 8 4 0x0).toArray
def d1553 : Chart :=
  let commands : Array Action := #[.empty, .directed .zero (.low 5)]
  ⟨[.tip,.run,.mark,.mark,.mark,.run],[2,49,14,14,14,49],(wordBlock 1 60 0xa000a000a000a0 ++
      wordBlock 1 4 0x0).toArray.map (fun i => commands[i]!)⟩

def b1553_0 : List Nat := wordBlock 24 6 0xa37756a372608482d58481097cc44f7cba9b
theorem h1553_0 : d1553.checked b1553_0=true := by decide +kernel

def bad1553 : List Nat := b1553_0
theorem ok1553 : d1553.checked bad1553=true :=
  h1553_0

def codes1555 : Array Nat := (wordBlock 8 60 0xe10000000000000000000000000000000000e1000000e10000000000e1000000e10000000000000000000000000000000000e1000000e1000000 ++
      wordBlock 8 4 0xe100).toArray
def d1555 : Chart :=
  let commands : Array Action := #[.empty, .directed .zero (.low 5)]
  ⟨[.tip,.mark,.run,.mark,.mark,.run],[2,14,49,14,14,49],(wordBlock 1 60 0x200008822000088 ++
      wordBlock 1 4 0x2).toArray.map (fun i => commands[i]!)⟩

def b1555_0 : List Nat := wordBlock 24 9 0xc8e9f2c7e356c08f8dbe8255b2ee97afdac39159948ab8c67e91d8
theorem h1555_0 : d1555.checked b1555_0=true := by decide +kernel

def bad1555 : List Nat := b1555_0
theorem ok1555 : d1555.checked bad1555=true :=
  h1555_0

def codes1561 : Array Nat := (wordBlock 8 60 0xe1000000000000000000e100000000000000e10000000000e100000000000000e1000000000000000000e100000000000000e10000000000 ++
      wordBlock 8 4 0xe1000000).toArray
def d1561 : Chart :=
  let commands : Array Action := #[.empty, .directed .zero (.low 5)]
  ⟨[.tip,.mark,.mark,.run,.mark,.run],[2,14,14,49,14,49],(wordBlock 1 60 0x80202080802020 ++
      wordBlock 1 4 0x8).toArray.map (fun i => commands[i]!)⟩

def b1561_0 : List Nat := wordBlock 24 9 0xb80221b7c964ab49ccaaebaea2e988a2d7b49423e88d4db38038a9
theorem h1561_0 : d1561.checked b1561_0=true := by decide +kernel

def bad1561 : List Nat := b1561_0
theorem ok1561 : d1561.checked bad1561=true :=
  h1561_0

def codes1571 : Array Nat := (wordBlock 8 60 0xe100e100e100e10000000000e100e10000000000e100e10000000000e100e100e100e100e100e10000000000e100e10000000000e100e10000000000 ++
      wordBlock 8 4 0xe100e100).toArray
def d1571 : Chart :=
  let commands : Array Action := #[.empty, .directed .zero (.low 5)]
  ⟨[.tip,.run,.mark,.mark,.mark,.run],[2,49,14,14,14,49],(wordBlock 1 60 0xaa0a0a0aaa0a0a0 ++
      wordBlock 1 4 0xa).toArray.map (fun i => commands[i]!)⟩

def b1571_0 : List Nat := wordBlock 24 48 0xc90f45c6d9a9c26e71bc6509bab2bdb87d21b411e9ad9aa1ac5635ac335faa2099a5b561a387d3a386dea377bfa37195a29ec6a29eb19df9ad9bc4119758d9910c748f9d258d678988fc5188e185849e81849d5b8483b5847ff88420b284208f81409d7f0b017eead97cd2b87cd0ce7cc5527cb8d47c19fc7c19d27a9fc972e41572bec270ae79708c056c43416c268b
theorem h1571_0 : d1571.checked b1571_0=true := by decide +kernel

def bad1571 : List Nat := b1571_0
theorem ok1571 : d1571.checked bad1571=true :=
  h1571_0

def codes1573 : Array Nat := (wordBlock 8 60 0xe100e1000000000000000000e100e100e100e100e1000000e1000000e100e100e100e1000000000000000000e100e100e100e100e1000000e1000000 ++
      wordBlock 8 4 0xe100e100).toArray
def d1573 : Chart :=
  let commands : Array Action := #[.empty, .directed .zero (.low 5)]
  ⟨[.tip,.mark,.run,.mark,.mark,.run],[2,14,49,14,14,49],(wordBlock 1 60 0xa00aa88aa00aa88 ++
      wordBlock 1 4 0xa).toArray.map (fun i => commands[i]!)⟩

def b1573_0 : List Nat := wordBlock 24 39 0xc61888c61857c61793c61762c5d61dc40fb8c19627bee91ebbdedabbdde5bbdd52bbdcf0b5b2ceb1e7feae8612ae857fae84ecae8459ad8068a651f3a22f4a927d48927c228d14478d135284b60e836f547c193f7c18ac784976740e48728c686fec3268bf1468bdee66b6d766b64465b2b565b1c0
theorem h1573_0 : d1573.checked b1573_0=true := by decide +kernel

def bad1573 : List Nat := b1573_0
theorem ok1573 : d1573.checked bad1573=true :=
  h1573_0

end Seven.GateBits.Sparsealpha1betaPlan34
