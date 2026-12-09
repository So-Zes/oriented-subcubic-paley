module

public import Draft.Core.GatePointBits
public import Draft.Core.GateChunkBits

@[expose] public section

/-! # Single-request tests for the signed exterior colours -/

namespace Seven.GateBits.Sparsebeta1betaPlan120

open GateTable PointBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def codes2523 : Array Nat := (wordBlock 8 60 0x81c3810981c30000810981098109810900000000000000000000000000008100 ++
      wordBlock 8 60 0x8109000081098109810900000000000000000000000000000000000000000000 ++
      wordBlock 8 8 0x0).toArray
def d2523 : Chart :=
  let commands : Array Action := #[.empty, .directed .zero (.low 4), .directed (.low 4) .zero, .directed (.low 1) (.low 6)]
  ⟨[.tip,.tip,.mark,.mark,.mark,.mark,.mark],[2,14,14,14,14,14,14],(wordBlock 2 60 0x7670666600000004 ++
      wordBlock 2 60 0x6066600000000000 ++
      wordBlock 2 8 0x0).toArray.map (fun i => commands[i]!)⟩

def b2523_0 : List Nat := wordBlock 23 60 0x8ba4d51040ea187f0430fde861fad0c3f52151e54283a283f249050bde09ccc40c171811c35005b45fc5bbbf6a757da8c4f8d755c464637f67c6ec0d8d9a791b1a2635082c69baa4d1c871957f63219dd630798c38f91790da2eabcc5d1748b7d651619b22c28b1573aa8ac1d115389b2945144dd9c288f165033091fd0023ef4847ce7c8f06e91c4ba2363f0c6a25c8d3a02995d52318e845ee4588a3310ffc5e156b8a0a03980b46b00dc9d ++
      wordBlock 23 40 0xb644936c8922d911edb223cb52dc96831b6cbb2ed8e04db0947b60a882c150a57b42dae3c3b5bf7d6b4406d63e64abe3fb556fb6a62eed42fcda7338f4e66f69bccb5303ada4db3b493602926ba51ae0b9fc245384b8662e67cc5ccc98b98d31730a5c284cb44b9951d0328bd8a4763a47a030
theorem h2523_0 : d2523.checked b2523_0=true := by decide +kernel

def b2523_1 : List Nat := wordBlock 24 60 0x7b2bc97a95bf7a0c9978f54c769d0875e53774c60073297c731df27306de72b7247276dc7276d2722114718b0470f4f4705ee4701e946fc8d46f32c46ee5806e9cb46e06a46d709a6d70946d30466cda846c44746bae646b18546ad80c6ad8026a957869ff6869c9d969c9cc6969586933c068d348683d3867a72867111866c6ed667b0865e4f8654ee864b8d86422c8638cbd638cb863571d62f6a862c11962c10c622afc615f565e936d5cfc1d5cc6855ba51d ++
      wordBlock 24 40 0xb8a51cb66d0ab66d07b66d04b66d01a603419fa56a9bc0919b8af999c8c99932b9989ca997708a96da7996446996198895ae5993ec298e83db8a765489e044898a84894a34881e1486f1f4865be4852fc18499b4848440836d9482ca99829fb9823489819e798072597eb0297e1a1b7cedf97bc1d97bb71f
theorem h2523_1 : d2523.checked b2523_1=true := by decide +kernel

def b2523_2 : List Nat := wordBlock 24 60 0xd902b7d902b4d8acefd8a007d85fb7d816dfd7f487d780d5d780cfd74081d6eabfd654afd5be9fd50636d43c26d1ed09d02ae3d02aded02adbd02ad9cf5f31ccfdceccbe18cca67ccc67becbd1aecb3b9ecb060fcb0609caa58eca6ff6ca4385ca0f7ec9796ec9175fc8e363c8e35ec8adcac84d4ec817bfc817b9c7b73ec7212ec70c58c6d6c0c68b1ec5f50ec5b558c55efec4690fc36739c2e694c078efc078eec078eac078e9c03899bbbe46ba6fd2b9f164 ++
      wordBlock 24 40 0xe51a3ae4e638e4bbf3e4842ae418fae41075e3ee1ae3580ae2c1fae22beae1b830e195dae16c90e14c68e0ffcde0ffcae0949be069badfd3aadf687edf6879df3d9adf0998dea78ade117add5d6fdcc75fdc8717dc8714dc314fdb9b3fdb78e7db6fc7db052fda6f1fda2ecfda18cbd9d90fd982b8d942ff
theorem h2523_2 : d2523.checked b2523_2=true := by decide +kernel

def b2523_3 : List Nat := wordBlock 24 3 0xe5b04ae5451ee54519
theorem h2523_3 : d2523.checked b2523_3=true := by decide +kernel

def bad2523 : List Nat := ((b2523_0 ++ b2523_1) ++ (b2523_2 ++ b2523_3))
theorem ok2523 : d2523.checked bad2523=true :=
  (PointBits.Chart.checked_append _ (PointBits.Chart.checked_append _ h2523_0 h2523_1) (PointBits.Chart.checked_append _ h2523_2 h2523_3))

end Seven.GateBits.Sparsebeta1betaPlan120
