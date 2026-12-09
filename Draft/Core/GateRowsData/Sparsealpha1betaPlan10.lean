module

public import Draft.Core.GatePointBits
public import Draft.Core.GateChunkBits

@[expose] public section

/-! # Single-request tests for the signed exterior colours -/

namespace Seven.GateBits.Sparsealpha1betaPlan10

open GateTable PointBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def codes1077 : Array Nat := (wordBlock 8 60 0xc10dc10dc10dc10dc10dc10dc10dc10dc100c100c100c100c100c100c100c100 ++
      wordBlock 8 4 0x0).toArray
def d1077 : Chart :=
  let commands : Array Action := #[.empty, .directed .zero (.low 4), .directed (.low 4) .zero]
  ⟨[.tip,.run,.run,.mark,.mark,.mark],[2,49,49,14,14,14],(wordBlock 2 60 0x6666666644444444 ++
      wordBlock 2 4 0x0).toArray.map (fun i => commands[i]!)⟩

def b1077_0 : List Nat := wordBlock 22 60 0x9e2e2a7616e9ce09a717fe9c50aa5543694809a50ab6941eda3fdfa8fe58a3f4068fc0ca105b67cb239f03467ba55dce782739dc9cd202731a59bfedb6fec1dbe8a76bcae9abd226ae229a5f1f695ddda31f368b56d7ce375b61296cb5659005d617835703fd5beb3524fc93b3c74a4c8d2886b4a1ae9085eb3a2eb8e741b39cfc8e6963367d0cacea6261c7c9834b1bd5684ebf6139d7829e5e0a70480455a00e7b80230f ++
      wordBlock 22 40 0xe5f87b8bbbfdaba1f6a9efda986f6a557d2853f49cb7d2638f4981fd2049f477f7ca505f164e7c21b7f066b7bf0deafc2b6befe9afbee2b9e69ee597fb69edad4393b48daec6c6fb1311eb404facf4feb38a7acd96eb1f3aac770ab1633a8873aa1baea5ba9a96a0ea4889a78dd6
theorem h1077_0 : d1077.checked b1077_0=true := by decide +kernel

def b1077_1 : List Nat := wordBlock 23 60 0xac574553c72aa77bf54ed32a9d5cd4b924a9267d51752ba1aeb542870a81cd150040a9d944532f3aa65d4f4cb852996c0d321d4a6415d4b31f3965dc72cb56e59525caafb294f4352289ea43671480c6a9015c520225a4026147d9378fb0951f3caa3d59747a75a8f2e8d1e3e7a2cdd5458a0e88f60d11dcca1f0ffc1baa680dcbd01a71a0304b3fcdaf7f8c0eff0bddf29af3dd1ea7b6b7ef11899dd9933bad1f7725fce67919cc661b97e37 ++
      wordBlock 23 40 0xceb79b9c2b0b3806766fb72cdef3d996ad730d2d65999dc61ef58b0ebb081215f362ebe694d7cba1af967f5ef50abd6975739f4ae71ff5ce1b2b9c0556bfa9ad6d4d5a9a4ab50cc569184ac66b158c98eb18e856316eac468958856aad805559ff6ab3a9156745eace11559afcab1adfd6335a
theorem h1077_1 : d1077.checked b1077_1=true := by decide +kernel

def b1077_2 : List Nat := wordBlock 24 60 0x788121767ddd75e64574d81e74d75a74d44a74d38674be217486157470a5741f377416cb73e85d73d2ed72a56d72a316729ab5725ed5725a3d72566970589e70493170432e6fc66d6fc2996fb5956e88a66e840e6e3bf96e26b16e1f096df9856df4ed6dce7d6da39d6d293a6d231a6ca27a6ca02e6c7b6e6bbef96b9b256b94196a6e366a34ca6a1f5a6a07a969df15698ded6986456982496979196969056966b96867ed685d3568145168107d6780b5676d69 ++
      wordBlock 24 40 0x8868e1886075885fb18739b1865ba9847951844e71834899831db982e68e82ca1d82c89582c7d182c649826c1982413981a3b98192e18118e280bff57fcb557edb6e7ec82d7ebe397eb2bd7eb0717eabd97ea8c97cbaf57ca5857aadbd7a984d7a10057a023d7a00b579fa9579f90d788b157888c9788431
theorem h1077_2 : d1077.checked b1077_2=true := by decide +kernel

def b1077_3 : List Nat := wordBlock 24 60 0xa9ed32a9e64ea9e58aa9e27aa9e1b6a8241ea7d852a616e6a53cbda46d97a41466a409aea1fdfea1fc76a1f656a1f4ce9ff9f69fef3e9fab1a9fa0629ef9859ef6759ef4ed9ef1dd9ee6fd9ebfba9e98ae9dbe159daf899d72e59c830a9c82dd9b947e9b69819b64e999b6c996b21d95a279959ad19597c1938a899181e98f97e98f71a18f6e918f6d098f69f98ebb698e90898d3f818cb26a8c83518a76dd8a76198a6dad8a6ce98893c1888a918874358869a5 ++
      wordBlock 24 39 0xc8dc19c68492c66cd6c6217ac6216bc5ee8dc4a9e2c49feec49472c1e655c1dbc5c1d295c07a02be7b56bc6e1ebab219ba9c9eba94f6b83e3eb580d1b4705eb38f29b35fb1b2c95bb2c93db188d5af8409af7ad9af5929ad6e65ac5591ac4946ac419eac4016ac3e8eac386eac36e6aa3c0eaa3156
theorem h1077_3 : d1077.checked b1077_3=true := by decide +kernel

def bad1077 : List Nat := ((b1077_0 ++ b1077_1) ++ (b1077_2 ++ b1077_3))
theorem ok1077 : d1077.checked bad1077=true :=
  (PointBits.Chart.checked_append _ (PointBits.Chart.checked_append _ h1077_0 h1077_1) (PointBits.Chart.checked_append _ h1077_2 h1077_3))

def codes1084 : Array Nat := (wordBlock 8 60 0xa10b0000a10ba10ba10ba10ba10ba10ba10ba10ba10ba10ba10ba10b00000000a1000000000000000000a1000000000000000000000000000000a100 ++
      wordBlock 8 60 0xa10ba10b ++
      wordBlock 8 8 0xa10b00000000).toArray
def d1084 : Chart :=
  let commands : Array Action := #[.empty, .directed .zero (.low 5), .directed (.low 5) .zero]
  ⟨[.tip,.mark,.mark,.mark,.mark,.mark,.mark],[2,14,14,14,14,14,14],(wordBlock 2 60 0x606666666666660040000400000004 ++
      wordBlock 2 60 0x66 ++
      wordBlock 2 8 0x600).toArray.map (fun i => commands[i]!)⟩

def b1084_0 : List Nat := wordBlock 22 60 0xa14dba79d4f9bb12a6e9fe9a480a678ae99d98a6741699c72a601679799ca3fdfa8feeba1e24685fafa1758e7bf499eee8a703b59b6e0e68b1f986c8a5eef5d7b8035d0e297338f5ae6a9674c258a7295992f565e9d5955b56461d57bee50dddd433a34c9af92f4fa4bc188ffb3e3fda98fc80b3d54ccf0f6e3c3aa8f0b9a3c2b58f00fb39a58cdf4ea376838d47d2287a78a1a0626efcc9803b25e24c46b7911ad6c46b4c ++
      wordBlock 22 40 0xfa1d7be8512f9256be2932f603afd77bbf5d5bfd719bf4012fcf71bf34eebccc12f2f30bcba76f1a22bc60e2f09acbc2466ef287bbc02aee70bbb9796ecfb1bb34d2ec74bfb195be9c03ba6b76e5c77b94963d0362f36cc3c8accf09ffac26e2ed1b9aaa61ea9f7b2a4207a87e4e
theorem h1084_0 : d1084.checked b1084_0=true := by decide +kernel

def b1084_1 : List Nat := wordBlock 23 60 0x967dbd2970fa4c7e147f6ea8fd8651f054a3db4d47b2028e194519af6a1425b4280e2841f25069afa0ce654178ce82e86d046d9a088b941054b81f83703e73e07afdc084ab80f6f701641e02657404bea8091b501205a021cbc0420f807f8700efbe011b7bfedd77f8414fee989fd5893fa8c67eadb4fd3cc9fa05b3f35fe7e6a74fcc8a9f98b33f174e7e2a04fc4ad9f88353f00667d802cfad229f50c7bea0077d3b76fa679df45fb3e89aa ++
      wordBlock 23 40 0xd29affa5113f4939be7a92bcf50cf9e955f3d249e67937c841ef87632f0d6f5e1987bc2db378597cf076dfe04cf7be16cf73130ee6015daa52bb08bbd5edddabdaf757afceaf5c8d5d3d5ab95ad5723b2adc84d555e3aa60bf52107ea3f61d46953a8c7ef5186aea244c542066a7a0054b4686
theorem h1084_1 : d1084.checked b1084_1=true := by decide +kernel

def b1084_2 : List Nat := wordBlock 24 60 0x8eaaf68eaac98e533e8bd01e8b388688fc9f88fc7d88294a8821a287fe6a87fb5a87f6c287f476853afa85335281c9c981c5f581418180263f80262e7fa7217fa5997fa34d7f9f797e45697e41957ad35e7a3c6d79d5fd79a42e796325790eed7892bd78775578595177f14e77e36977ac66758cb1756ed5756b01745e62742c9e74280673c9e5738e2d73868572b3c2718c3a71892a7187a2718492707baa707402706f6a703b5a6cd7226bab0269fd97695ccf ++
      wordBlock 24 40 0xb88e21b6da3ab6442aac19b1ac0c06a8cedaa79411a60a52a60a43a6067ea6066fa510f1a47029a35755a340f9a090ad9fb87f9fb8619fb6339fb6159e1b7d9d7ab59c39259b0c199aa97d9aa9589948619943c9985c91985bcd9857f998536197863197819991d79e91ab41900f598f94ce8eaf8e8eaf61
theorem h1084_2 : d1084.checked b1084_2=true := by decide +kernel

def b1084_3 : List Nat := wordBlock 24 60 0xd08729cf53b7ce2ee9cc5d41cc5289cc51c5cc4df1cc4959cc27a9cc1cf1cbe6bdcbbbddcba66dcb7b8dcb73e5cafbb1cac5f1cac159caa37dca9ee5ca632dca5e95ca5ae9c999d1c9990dc99539c990a1c91959c903c1c8ff29c8e14dc8dcb5c8cd8dc8a0fdc89c65c7d7a1c7d309c6d2b5c6ce1dc420b9c41e6dc41479c3e069c28969c1642dc161e1c15f95c15d49c0c739c00aaabf9b19bca16abc7d6ebc75c6bc363ab9c88ab93a22b9389ab9364eb9327a ++
      wordBlock 24 40 0xdd3dcadd12eadca79ddb0d3ddaf7cddaed15dad7a5dad3d1daa53ada9d92da6bceda6982da4ba6da495ada247dda0f2ada0c1ada0782da0536d983b5d85db5d85b69d7b6ead7af42d77d7ed77b32d7736dd75d56d75b0ad720dad71932d40b89d36ac1d35b71d35241d33529d1b71dd1b659d1b349d1b285
theorem h1084_3 : d1084.checked b1084_3=true := by decide +kernel

def b1084_4 : List Nat := wordBlock 24 41 0xe57b16e4855de48189e479e1e4760de44fc5e44bf1e43986e3d919e3c3a9e3c221e3bfd5e3bc01e3b8f1e3a381e2a0aee295f6e26b16e2605ee25bc6e221a1e22019e21dcde219f9e1b666e148eae14516e100fde0fd29e0f581e0f1ade0d3c6e0cb65e0c791de9d41de996ddd7e1add533add502add4b92dd4946
theorem h1084_4 : d1084.checked b1084_4=true := by decide +kernel

def bad1084 : List Nat := ((b1084_0 ++ b1084_1) ++ (b1084_2 ++ (b1084_3 ++ b1084_4)))
theorem ok1084 : d1084.checked bad1084=true :=
  (PointBits.Chart.checked_append _ (PointBits.Chart.checked_append _ h1084_0 h1084_1) (PointBits.Chart.checked_append _ h1084_2 (PointBits.Chart.checked_append _ h1084_3 h1084_4)))

end Seven.GateBits.Sparsealpha1betaPlan10
