module

public import Draft.Core.GatePointBits
public import Draft.Core.GateChunkBits

@[expose] public section

/-! # Single-request tests for the signed exterior colours -/

namespace Seven.GateBits.Sparsebeta1betaPlan285

open GateTable PointBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def codes4672 : Array Nat := (wordBlock 8 60 0xe3000000e3000000e3000000a100a100a1e3a187a100a100a1e3a187e3000000e3000000e3000000e3000000a100a100a1e3a187a100a100a1e3a187 ++
      wordBlock 8 4 0xe3000000).toArray
def d4672 : Chart :=
  let commands : Array Action := #[.directed (.high 3) (.low 3), .directed .zero (.low 4), .directed (.low 1) (.low 5), .empty]
  ⟨[.tip,.tip,.mark,.run,.mark,.run],[2,14,14,49,14,49],(wordBlock 2 60 0xbfbfbf77647764bfbfbfbf77647764 ++
      wordBlock 2 4 0xbf).toArray.map (fun i => commands[i]!)⟩

def b4672_0 : List Nat := wordBlock 24 60 0x97fb5d9772e1976d8590d7e390d7e08ad0198ad013827b5d827b5c7ab9f67ab9f1738bb3738baf6e17066e17046b86816b56cf6b56cd6b440d6ae3586ae3546ad3806abdd469fc9469fc9369dcba69b18c64db8764bbac64abd75da0135d9d6556a41d569ec14f75d24f7076483d0348324b40e6e740e43939e06d39d5b532bca632b74a32b22232a76a329c803291c8328a513287a3327a3e3274e2325f0d325c5f2ea5882ea58526d8a526d8a41752c61752c4 ++
      wordBlock 24 36 0xc83ccdc44235c288a4c2889ec28899c2831ec2831cc266c3c21525c027c6bbed87bbed7bbbed78bbe2afbbe2acbbbb30bb5a59bb06bab73b18b5e59fb3257baeb76daeb767aeb754aeb491aeb490ae6568ad90f1ac7a85a9113da662a6a1bb549ea12d992c769929c8980615
theorem h4672_0 : d4672.checked b4672_0=true := by decide +kernel

def bad4672 : List Nat := b4672_0
theorem ok4672 : d4672.checked bad4672=true :=
  h4672_0

def codes4674 : Array Nat := (wordBlock 8 60 0xe3a1000000000000e3e3000000e30000e3e3000000e30000e3a1000000000000e3a1000000000000e3e3000000e30000e3e3000000e30000 ++
      wordBlock 8 4 0xe3a10000).toArray
def d4674 : Chart :=
  let commands : Array Action := #[.empty, .directed (.low 1) (.low 5), .directed .zero (.low 4)]
  ⟨[.tip,.tip,.mark,.run,.mark,.run],[2,14,14,49,14,49],(wordBlock 2 60 0x6000501050106000600050105010 ++
      wordBlock 2 4 0x60).toArray.map (fun i => commands[i]!)⟩

def b4674_0 : List Nat := wordBlock 24 60 0xa45ac2a40070a3ff7ba34ff4a3428ea1bb529d8b089d1ae19cb1cb9ca9c19c39359bd6a39bc93d9b68609b584c6322bd62420662411162407e62401c61da155c4f8a5c4ef75c4e645c4dd15b11d15a7b2d55bda1548913537d7f52b3f251ee394f95f94effe94df1ce4cc1df4c51804c505a4c4f654c4f34473fec46c383461803448a7644304f43042f40abef405a5d3fc5153e58a53d33693b3a193aa4093977e9381da33812eb37065d37010136b3af36b101 ++
      wordBlock 24 30 0xc81a9cc81976c6c8c9c5a2c9c597adc0d6afbfe33abfe245be9c1abe747eba9ebaba8ea6b9d0f9b9c0e5b89f4db89e27b73b17b30b91b309a7b0d812b03f84b00cccac27bbac1fb1aac25faaba55a9825ca98072a91139a46828
theorem h4674_0 : d4674.checked b4674_0=true := by decide +kernel

def bad4674 : List Nat := b4674_0
theorem ok4674 : d4674.checked bad4674=true :=
  h4674_0

def codes4680 : Array Nat := (wordBlock 8 60 0xa1e3a10000000000a1e3a1000000000000000000000000000000000000000000a1e3a10000000000a1e3a10000000000 ++
      wordBlock 8 4 0x0).toArray
def d4680 : Chart :=
  let commands : Array Action := #[.empty, .directed .zero (.low 4), .directed (.low 1) (.low 5)]
  ⟨[.tip,.tip,.mark,.run,.mark,.run],[2,14,14,49,14,49],(wordBlock 2 60 0x640064000000000064006400 ++
      wordBlock 2 4 0x0).toArray.map (fun i => commands[i]!)⟩

def b4680_0 : List Nat := wordBlock 24 12 0xbaa8dfaa8fd7a4908b96bc368efb157f77ad539042538ae6468b414688933e7e2b3e7373
theorem h4680_0 : d4680.checked b4680_0=true := by decide +kernel

def bad4680 : List Nat := b4680_0
theorem ok4680 : d4680.checked bad4680=true :=
  h4680_0

def codes4700 : Array Nat := (wordBlock 8 60 0xe30000000000000000000081e3814781e38147810000008100000000e3000000e30000000000000000000081e3814781e381478100000081000000 ++
      wordBlock 8 4 0xe30000).toArray
def d4700 : Chart :=
  let commands : Array Action := #[.empty, .directed .zero (.low 3), .directed (.low 2) (.high 2), .directed (.low 1) (.low 5)]
  ⟨[.tip,.tip,.run,.mark,.mark,.run],[2,14,49,14,14,49],(wordBlock 2 60 0x300000767640403030000076764040 ++
      wordBlock 2 4 0x30).toArray.map (fun i => commands[i]!)⟩

def b4700_0 : List Nat := wordBlock 24 60 0x55600654d1cf54596a5433e95274c6524c324f385e4f12dd4e7cc44e31af4e0f4d4d08b14ce0184c6f8c4c24844bff00495bb848a3c848a33548551c480a15480a07477bd5472c0446e5ca46753945fcd444680144183043ef9c41542d40be22404d8a3ffdb93f46ee3ef71d3ece893ce9e53cc1513c9ee339d611398b0f38f1fc385f0f37397b3733bd36c23c363118354c06354927348c6d33fe3833da9e33d2012b510a244b451cf487163e950f1057079238 ++
      wordBlock 24 40 0x9b79ff9ae1d399b02498d49b87644d852c13799fea7907c37271a56fa1446374a662de7c62985a608b226060d25f5a365f34b25ec4265e791e5e539a5de8ff5de7d95dbd8c5dbd705c68d05b1f065a186a59f2dc5954fc5911ce58ec4a58c6c658563a57233357223e57049656df0f56df0855d86b55889a
theorem h4700_0 : d4700.checked b4700_0=true := by decide +kernel

def b4700_1 : List Nat := wordBlock 24 60 0xba405dba4056ba38b7b76fecb75210b724e3b66950b64b74b625e6b58fe0b562b4b544d8b51f54b4f9d0b22ee5b20ebdb20b7cb14dc8b104e0af0af9af081aae39f4adc3d9ad2dccacfdc1acfae2ab4ba1ab2619aab004aa4505aa19f4a9ceeca9a968a983e4a93e69a918e1a91368a91353a8a2cca73131a70630a69594a5260ca4b582a4685fa41f70a41d74a41d51a3aee6a361c3a316d8a2a84aa25b27a10983a0e3ffa0be7ba09b12a04def9dca949c809b ++
      wordBlock 24 26 0xc62fa9c629ebc5f795c53674c51ba8c4a7fec47addc3ea5dc37441c2754fc21539c20f7bc1b20bc14927c12651bfd200bf1434bdc4c8bd979bbc15eabc0d4dbbb572bb0f4ebb06b1ba83c0ba65e4
theorem h4700_1 : d4700.checked b4700_1=true := by decide +kernel

def bad4700 : List Nat := (b4700_0 ++ b4700_1)
theorem ok4700 : d4700.checked bad4700=true :=
  (PointBits.Chart.checked_append _ h4700_0 h4700_1)

def codes4702 : Array Nat := (wordBlock 8 60 0x81e3810981e3000081e381098109810900000000000000000000000000000000 ++
      wordBlock 8 60 0x81e3810981e3000081e38109810981090000000000000000000000000000000081e30000 ++
      wordBlock 8 8 0x81e3000000000000).toArray
def d4702 : Chart :=
  let commands : Array Action := #[.empty, .directed (.low 4) .zero, .directed .zero (.low 4), .directed (.low 1) (.low 6)]
  ⟨[.tip,.tip,.mark,.mark,.mark,.mark,.run],[2,14,14,14,14,14,49],(wordBlock 2 60 0xb9b0b99900000000 ++
      wordBlock 2 60 0xb9b0b99900000000b0 ++
      wordBlock 2 8 0xb000).toArray.map (fun i => commands[i]!)⟩

def b4702_0 : List Nat := wordBlock 24 60 0xb089c3b089b3ae7974ad0a46acba67acba5eacba5bacba4bac91c0aa398ba87760a8775b9c50b49c28109c280b97effd97effc97efe497efdd93d0b691c07f90512d90512c90511490510d90014e8fd8cb75074b731f976c8a9c6b13776b137461212660d15f60d15c5e7ddc5a5e9b584e4c584e46584e44584e3e56df0c568f3356669856669256669056668a41c4af3a25df20ec641d1cfc1bd04419bb2715a3d90cb3650af5f8090e440663170514950293af ++
      wordBlock 24 40 0xf27be4ee1b2cee1b12e7ebb1e7eb9ce7eb95e7eb8ee67c5ce67c42e603fde603e8e603e1e603dae11217e10c59e1097adcd220dccc62dcc983db3576db2fb8db2cd9d577cfd36f5cd161fecf4d04cd42c7cb3280c9c32ec9735fc94accc8972ec7b61cc7b616b4a916b331ecb331e6b2b973b089cfb089c6
theorem h4702_0 : d4702.checked b4702_0=true := by decide +kernel

def b4702_1 : List Nat := wordBlock 25 60 0xafd6e75738092b59fa95acfd2acc312d6442f2b1d04158e81ea75309d11199e888cb3444644a2231ed095b0e804e3d4027169e53cbcf29e26794ee93ca76d9e2bdb4f15eba777d2b3ae0899d6ebece62f666e1c2136e88c9b293e4d8b3e2642b332f6f4196d810cb041924f1a91259db591b70348db80a463feb223edd90e726c7fb9e23f82331f9e9e8fcf4d44e7cba1aef0d06b4ff835a7c41ad3c60d69c704a4a882525240b965e05cb2102e5898172bdc0af3d20579e0fcbdfc ++
      wordBlock 25 40 0xdaeb896cf271b1f29538eddddc76c8ae32ac87165e63873a42c3779d61b26db0cfd5d855290c1f018e0864e301441d7db87cbedc3ddec41e6f4f4d17a54e5bbc471dd97fe6ec33597619abbad097dd32036de6ceb6dbf4db6dbb95b378dad8904d6bfd1eb5b3875a547ead21d97671f3eb1d15bd8b9c96c37607616ffd
theorem h4702_1 : d4702.checked b4702_1=true := by decide +kernel

def b4702_2 : List Nat := wordBlock 26 60 0x91559fa4159e1905677a3bcfff8ebbb9e3aeee68e08f9e2e9f988b9496e28e87c899aade266ab68932f5e122f7d8479a4211e67f84799fa11e6668411f260fd19f830bdd20c2f63830bd8a0c2f4a83008de0812ca812238dfe8c467f742c9fdd0b07d5d95df38ea37cbcc0df181627c60581ed3be7762f56dd8745e75b569dd65f8e7597e29d65f7e7597da5d459f774af509d2902674a4089d2901674a4005bc044f6f01135bc04476f01091bbbb626e8726dba1c996e8724dba1c706e699e9b60446 ++
      wordBlock 26 40 0xa4886fa921e7da4045268f3031a37873a8dde8da319d9e8c4524a31078e8aa537a29fece86d7ffa173cc684ee19a11f62682b5e8a09c15680b057a018c7e7ee6809ebdc16685aad9a16a1e6811ae9a0466e6672f9999cb4e65fcda997f2e2625a9298969fe622d72988b5425a690a967e20659f87e9647c6a4943cf91cf8ca457467
theorem h4702_2 : d4702.checked b4702_2=true := by decide +kernel

def b4702_3 : List Nat := wordBlock 26 60 0xbaa9076ea9d08ba0035ee7f9c2b89bcfee0f817b821e32e08077b805c02df35e8b7a7f62dd467eb6cfbb2db1b77b655ce2d6db81b587fbed4f3cdb52a31ed30466b4b9a62cd07d9b2b5476c20a2dafa178abe85ddaf8f3c2be3ce9af8f36ebe3cc6af278babc9e29af09feeb885d4ae21736b885bfae216aab85893ad80146b10b46ac41312ad0fdcab32d5aacc4d4aae62d2ab4dacaacba96ab2823a9c36d2a54b84a8ffdaaa183caa8398329f495fa7c8f729bccaea6cbbc2999243a5ec06a971484 ++
      wordBlock 26 36 0xc83eb531c955cc698a8314b10ec52c41f14b0f9c52c393146821c4b256b12c953c4b251712c930c494cf712533ac42f8cb0eb105c3a0f570e83d2c19f07f0216a7bff8faef7f7f9bdebbfaf7aefdbd84116f59a33bd668b2f59a1ebd66826f1f7e2bc7df86f1cacbbc72b12f1cab6bc72a86edb5c4
theorem h4702_3 : d4702.checked b4702_3=true := by decide +kernel

def bad4702 : List Nat := ((b4702_0 ++ b4702_1) ++ (b4702_2 ++ b4702_3))
theorem ok4702 : d4702.checked bad4702=true :=
  (PointBits.Chart.checked_append _ (PointBits.Chart.checked_append _ h4702_0 h4702_1) (PointBits.Chart.checked_append _ h4702_2 h4702_3))

def codes4704 : Array Nat := (wordBlock 8 60 0x810981098109810900000000000000000000000000000000000000000000000081098109810981090000000000000000 ++
      wordBlock 8 4 0x0).toArray
def d4704 : Chart :=
  let commands : Array Action := #[.empty, .directed (.low 3) .zero, .directed .zero (.low 3)]
  ⟨[.tip,.tip,.run,.mark,.mark,.run],[2,14,49,14,14,49],(wordBlock 2 60 0x999900000000000099990000 ++
      wordBlock 2 4 0x0).toArray.map (fun i => commands[i]!)⟩

def b4704_0 : List Nat := wordBlock 24 60 0x7e28c57c1b91799ffc7952c477458c75c8da747ef170a7d16fa1386f836a6e7cce6dbf1d6167705e0d5d5d2c3b5666aa503efd4f385a4f38584d76294832a9456ea24154474154463be34f39d63a39d63631f12131f11f31f11131a15030ea852f6b762edd4d2bc9792b51042a4a6d29bc362943e22943d12943cd27369925520a244b6a2422c52367301e46241c168d1b0ff11902b91902b81902b118da25184be7163eae15eee51350601249c40d49770a35a3 ++
      wordBlock 24 36 0xc5cc84c16eabb97d23b95f45b76fe0b76fddb279edac5239abb69bab4b9bab4b96a4b595a4b594a1a1aca15485969c5c969c5b969c549388889281ec917b508f2ac78e242b8e24298e241b8d1d8f8b105787644786c8b185ef4084506e82ae418036017f2f657e28da7e28c9
theorem h4704_0 : d4704.checked b4704_0=true := by decide +kernel

def bad4704 : List Nat := b4704_0
theorem ok4704 : d4704.checked bad4704=true :=
  h4704_0

end Seven.GateBits.Sparsebeta1betaPlan285
