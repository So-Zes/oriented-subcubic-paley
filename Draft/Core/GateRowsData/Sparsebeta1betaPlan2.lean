module

public import Draft.Core.GatePointBits
public import Draft.Core.GateChunkBits

@[expose] public section

/-! # Single-request tests for the signed exterior colours -/

namespace Seven.GateBits.Sparsebeta1betaPlan2

open GateTable PointBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def codes176 : Array Nat := (wordBlock 7 60 0x1940650194065019400001940000194065019406500000000000000019406501940650194000019400001940650194065 ++
      wordBlock 7 4 0x0).toArray
def d176 : Chart :=
  let commands : Array Action := #[.directed (.high 2) (.low 2), .empty]
  ⟨[.tip,.tip,.run,.mark,.mark,.run],[2,14,49,14,14,49],(wordBlock 1 60 0xfaabbaaffaabbaa ++
      wordBlock 1 4 0xf).toArray.map (fun i => commands[i]!)⟩

def b176_0 : List Nat := wordBlock 23 39 0x17757b2b8803d24643a3aee13f8c6a7f112cfe1929fc2613efa9e4481946698c8524970612a208f19c11d0d823831046f9dff796be0c42746a02e8d1b9d19edba334873db46daf385a44ec33f3895a0efeafeb455fcee26c1d849534492a43ce9a499a24ee2c0eea58193c78f21881288
theorem h176_0 : d176.checked b176_0=true := by decide +kernel

def bad176 : List Nat := b176_0
theorem ok176 : d176.checked bad176=true :=
  h176_0

def codes178 : Array Nat := (wordBlock 8 60 0xd008700000000000d00870000000000870087000000000087008700000000000d008700000000000d008700000000008700870000000000870087 ++
      wordBlock 8 4 0x0).toArray
def d178 : Chart :=
  let commands : Array Action := #[.directed (.high 3) (.low 3), .empty, .directed (.high 5) .zero]
  ⟨[.tip,.tip,.mark,.run,.mark,.run],[2,14,14,49,14,49],(wordBlock 2 60 0x645564554455445564556455445544 ++
      wordBlock 2 4 0x55).toArray.map (fun i => commands[i]!)⟩

def b178_0 : List Nat := wordBlock 23 48 0xc1aa2983094afa0395961c5b20d5363849692130d11426a026832a3c3e4ec6bc98dcf84879506dae609b2fbc51cf7712b4e8206dac606b58b186a51a4d4a0fda4cd6b4616767e402cfc36d9d88bb3534d668b34cb5439615f6a5fe8e400282800130f619f9e78373a9e1658831c89c0091127d20e784402ab4804c38aa9e4152e44284ce850953884499
theorem h178_0 : d178.checked b178_0=true := by decide +kernel

def bad178 : List Nat := b178_0
theorem ok178 : d178.checked bad178=true :=
  h178_0

def codes184 : Array Nat := (wordBlock 8 60 0xa9000d000000a9000d000d0000000000a9000d000000a9000d000d0000000000a9000d000000a9000d000d0000000000a9000d000000a9000d000d ++
      wordBlock 8 4 0x0).toArray
def d184 : Chart :=
  let commands : Array Action := #[.directed (.high 5) .zero, .empty, .directed (.high 4) (.low 4)]
  ⟨[.tip,.tip,.mark,.mark,.run,.run],[2,14,14,14,49,49],(wordBlock 2 60 0x645644556456445564564455645644 ++
      wordBlock 2 4 0x55).toArray.map (fun i => commands[i]!)⟩

def b184_0 : List Nat := wordBlock 23 48 0xbec4ff7c386ecdc50d951809588b729e4f5ac389b4f150693066d0192d9c76db30a2f5fe972bfd2dd74cd92e3be85383c8a7078136517a691e93e1cb87bc9a8f791c9ef2083de3ae7bc698f78ba9ef144338d32671a60bb72c173f731f515a3de7207bccb8f79661ef26a3de4107bc698f78a20fea541ef5dc3dea307bd150f79c81ef2cc3de4107bc51
theorem h184_0 : d184.checked b184_0=true := by decide +kernel

def bad184 : List Nat := b184_0
theorem ok184 : d184.checked bad184=true :=
  h184_0

def codes194 : Array Nat := (wordBlock 7 60 0xd003400d003400d00000650000065003400d003400d000000d000000d003400d003400d00000650000065003400d003400d ++
      wordBlock 7 4 0xd).toArray
def d194 : Chart :=
  let commands : Array Action := #[.directed (.high 5) .zero, .empty, .directed (.high 2) (.low 2)]
  ⟨[.tip,.tip,.run,.mark,.mark,.run],[2,14,49,14,14,49],(wordBlock 2 60 0x544444565644445454444456564444 ++
      wordBlock 2 4 0x54).toArray.map (fun i => commands[i]!)⟩

def b194_0 : List Nat := wordBlock 22 60 0x663edd7827f5df455607a6581c4d5732c5528854d8a04f481137c594d509d2cb684acd7d28ddc499769255c6471331158bc44d79912fb142f8c0fb7943d07c8f2b5c3c8d50f23523c7f2ceb0f8362924cd4c73332f4c83ad2df444b332f2b0bdca767529033c9f06b2720e496fd925697c925f72479048b5bf21a4f48225d2053e0814f720528c7abb11d8a844ba82099fe413ecd03997c0c34302804807d3c016b0403831 ++
      wordBlock 22 40 0xb7c382de8c1b41ec2cc481afeccebfa0da62be28845ca2069e72fb69b08ea6291a92a99a4a9718ec33a3a3688e210629e858a069625cb4865fa617b098558621523d81d1b5f6dd17a7319e6735793189e24307764a9d7bc0758265d3d2974d931d2d1974b455c07466896c99fa0e
theorem h194_0 : d194.checked b194_0=true := by decide +kernel

def b194_1 : List Nat := wordBlock 23 44 0xc2bcbf7d449ef1fe9ddd6b0bbab77746326c7f2cd7118fae1f4b5bb9cead3345301d7a5f99f462fe287a4fd0ece99fd1f735c932635d84891eb91218b212f92322044638238a7ad914e64623c38426b38822e2f017ee602c443f82bb7cf83ef12df9e22a4ba30e070fa1eddceb5b956a3561216a754ccf228990198b0def1
theorem h194_1 : d194.checked b194_1=true := by decide +kernel

def bad194 : List Nat := (b194_0 ++ b194_1)
theorem ok194 : d194.checked bad194=true :=
  (PointBits.Chart.checked_append _ h194_0 h194_1)

def codes196 : Array Nat := (wordBlock 8 60 0x87000d000dc1000087000d00000069000d008700000069000d0087000dc1000087000d000dc1000087000d00000069000d008700000069000d0087 ++
      wordBlock 8 4 0xdc100).toArray
def d196 : Chart :=
  let commands : Array Action := #[.directed (.high 3) (.low 3), .empty, .directed (.high 5) .zero, .directed (.low 3) (.high 3), .directed .zero (.high 5)]
  ⟨[.tip,.tip,.mark,.run,.mark,.run],[2,14,14,49,14,49],(wordBlock 3 60 0x20a2a120a24b28824b2882a120a2a120a24b28824b288 ++
      wordBlock 3 4 0x2a1).toArray.map (fun i => commands[i]!)⟩

def b196_0 : List Nat := wordBlock 24 60 0x394b5339131b389fcc388d1f383f5b37b95f3793d4370dd836752f35885c3522f833e61c2d2c0e2c2a3425fdca247bc7205659202ec11f02a11eefe51eefe21ec1b71e875d1e76af1e749b1e6c931dcddd1d4d521d1aef1cf56d169f68161f3f11f6d61151921135e6111062110be711068a10723a1063140fcd040f82010f81ff0ef0680ed92b0ec66a0ad05d0ab6c50aa82b0a95690a93f30a914109fddf0943c508427e0828ed08036f08036e07a5a0076d5d ++
      wordBlock 24 24 0x935c5b8c534b7dbf0a5deedc5dede75741b6573fcc527a455183ee515e6a51262451136249e64449e51e42a16342000841ed4641da8441b5003c3e493a645d3a2c173a19553a0693
theorem h196_0 : d196.checked b196_0=true := by decide +kernel

def bad196 : List Nat := b196_0
theorem ok196 : d196.checked bad196=true :=
  h196_0

def codes200 : Array Nat := (wordBlock 7 60 0x11c000011c000000006500000650000000000000000000000000000011c000011c0000000065000006500000000000000 ++
      wordBlock 7 4 0x0).toArray
def d200 : Chart :=
  let commands : Array Action := #[.empty, .directed (.high 2) (.low 2), .directed (.low 2) (.high 2)]
  ⟨[.tip,.tip,.run,.mark,.mark,.run],[2,14,49,14,14,49],(wordBlock 2 60 0x2020010100000000202001010000 ++
      wordBlock 2 4 0x0).toArray.map (fun i => commands[i]!)⟩

def b200_0 : List Nat := wordBlock 22 9 0x370087da3fef4ede5d28b773998ccdd0232121fa65da5995d7
theorem h200_0 : d200.checked b200_0=true := by decide +kernel

def bad200 : List Nat := b200_0
theorem ok200 : d200.checked bad200=true :=
  h200_0

def codes202 : Array Nat := (wordBlock 8 60 0xd000d000d000d000d000dc10dc10d0000000d00000000000d000d0000000000000000000d000d000d000d00000000000dc10000000000000d000d ++
      wordBlock 8 60 0xd000d000d000dc10dc10d0000000d00000000000d000d0000000000000000000d000d000d000d00000000000dc10000000000000d000d0000000d ++
      wordBlock 8 8 0xd000d000d).toArray
def d202 : Chart :=
  let commands : Array Action := #[.directed (.high 6) .zero, .empty, .directed .zero (.high 6)]
  ⟨[.tip,.tip,.mark,.mark,.mark,.mark,.run],[2,14,14,14,14,14,49],(wordBlock 2 60 0x444444885455445555444455495544 ++
      wordBlock 2 60 0x444488545544555544445549554454 ++
      wordBlock 2 8 0x5444).toArray.map (fun i => commands[i]!)⟩

def b202_0 : List Nat := wordBlock 23 60 0x670b48c3836d812a3ab51ff528bdaa5100d1eafba3d4d1472cd68e195d19ff020c4ca40f90a81eba103ceba06f1f40d8e27f91d8fd1bb9f9b6d3f317e7e5844fc9b19f8e073f16b27e22acf828b9f03c03e071e7c0d78f81969f02fc3e05967c0a68f81349f02383e040e7c0758f80d29f01743e02867bdec4f7a819eb4fe3d69d2391b107208a0c16e0181cb0278530495a288c50f0f62d01eba402bf5604efe2093f5e0d0da0182b202ddf6 ++
      wordBlock 23 40 0x8d208919ae9e2ff0445f0a288336310622dfb421bed7887da650fb48b1f65113ebcbc7d59c0f86fd1f0ca33e16987c2278f83a39f05f03e09327c0250f7d855ef920bdf2107be3bef7c6b9ef8bebdf14c7be236f7c3a9ef85cbdf0887be0aef7c099ef7fabdefc47bd15ef76d25da43d3b4873
theorem h202_0 : d202.checked b202_0=true := by decide +kernel

def b202_1 : List Nat := wordBlock 24 60 0x7c89a37c81997c798f7c71857c3f0b7c1e737c19177c110d7c0e5f7c09037c03a77c00f97bfe4b7bcf437bcf127bcee17bceb07bce7f7bce4e7bce1d7bcdec7bcdbb7bcd8a7bcd597bcd287bccf77bccc67bc54f7bbd457bb53b79c16a79c075746fa3746f957164e46d217e69face69facc6721de64ec9e630b1162fdab60d22e5dc0de5d9c485d2bbc5d054a5cfd405cf5365ced2c5b8b9e5ad00a5ac2a4593094589d4e5143dd50d3514a3f7648332c469139 ++
      wordBlock 24 40 0xb79168b7895eb5fc87b58bfbb5712fb333bbb14642b12683a70c96a4ff42a250e0a13808a138079e36709c29389b9e429b2dd29ae2ae9a4cba9a3f549a374a9a31ee98625f980ec8969a9b968a87935e48927d30926d1c860fa284b3c483d2ac81f5b77dab047daa717d8b3e7d83347d60117caf357c8a44
theorem h202_1 : d202.checked b202_1=true := by decide +kernel

def b202_2 : List Nat := wordBlock 25 60 0x84ae0642420be0ec2bd0751b3838c824161bd1f97d9cf9981e7ccc0e3d227b9e4a8d0f24702783c0dbc1bdf9e0871aee8d8f76643cbaca55dd651dcea6d5a7462ed3a26131d0753ce4bd8b725bedb8a369dc50a3ee070a1702c09b78a0bdbc4aaedc7ba76dfab9b67f771b3745ed62e896b0c85b57e38da7ac68d398a769beedb48a5eda058aecf9e4a67c71b3369a0997be16c5fb4862487831243b17fa636bd75d35db44dae99c1d743908b93b6c5c77efae37f2d71a4cab8cfb7 ++
      wordBlock 25 40 0xbbb0df5dd86a6cd83eb61c669aece5156a0c6ab506274ea740a6c734536399e9519a148ecd5a446f9d21fe628e72e1450e7fa255acd1194a285a21742c0f7a071c94fed3127f69513ed390957cf649ffebe4412ef20c6039062fac6af08235783913a10388c9e5c3d9b361a511d0d20848613dbc309cca176e57095eeb
theorem h202_2 : d202.checked b202_2=true := by decide +kernel

def b202_3 : List Nat := wordBlock 26 12 0xc762ad70771a7b2f273e060aaf7326065afdee36bb139dac8f2f6a093957d81135e7f2c5786b34
theorem h202_3 : d202.checked b202_3=true := by decide +kernel

def bad202 : List Nat := ((b202_0 ++ b202_1) ++ (b202_2 ++ b202_3))
theorem ok202 : d202.checked bad202=true :=
  (PointBits.Chart.checked_append _ (PointBits.Chart.checked_append _ h202_0 h202_1) (PointBits.Chart.checked_append _ h202_2 h202_3))

def codes204 : Array Nat := (wordBlock 8 60 0x65004700650047c1000065c1000065006500000065000000000000000000000065004700650047c1000065c10000650065000000650000 ++
      wordBlock 8 4 0x0).toArray
def d204 : Chart :=
  let commands : Array Action := #[.empty, .directed (.high 2) (.low 2), .directed .zero (.high 5), .directed (.low 2) (.high 2)]
  ⟨[.tip,.tip,.run,.mark,.mark,.run],[2,14,49,14,14,49],(wordBlock 2 60 0x1313818110100000131381811010 ++
      wordBlock 2 4 0x0).toArray.map (fun i => commands[i]!)⟩

def b204_0 : List Nat := wordBlock 24 27 0xb5a4b7a6419fa22735526ce345f02d403dee36daf5351362342fb131041031040c2ffd702fe4c6277b44277b43256e0b2529f522a1db2094a31c9d3c1c9d3a1882ca17fbc4156c0914656d0dca840ab6b0
theorem h204_0 : d204.checked b204_0=true := by decide +kernel

def bad204 : List Nat := b204_0
theorem ok204 : d204.checked bad204=true :=
  h204_0

def codes208 : Array Nat := (wordBlock 8 60 0x8700870000000000870087000000000000000000000000000000000000000000870087000000000087008700000000000000000000000000000000 ++
      wordBlock 8 4 0x0).toArray
def d208 : Chart :=
  let commands : Array Action := #[.empty, .directed (.high 3) (.low 3)]
  ⟨[.tip,.tip,.mark,.run,.mark,.run],[2,14,14,49,14,49],(wordBlock 1 60 0x505000005050000 ++
      wordBlock 1 4 0x0).toArray.map (fun i => commands[i]!)⟩

def b208_0 : List Nat := wordBlock 23 6 0x294876c2747178d414baa6e136fda175f94
theorem h208_0 : d208.checked b208_0=true := by decide +kernel

def bad208 : List Nat := b208_0
theorem ok208 : d208.checked bad208=true :=
  h208_0

end Seven.GateBits.Sparsebeta1betaPlan2
