module

public import Draft.Core.GatePointBits
public import Draft.Core.GateChunkBits

@[expose] public section

/-! # Single-request tests for the signed exterior colours -/

namespace Seven.GateBits.Sparsebeta1betaPlan196

open GateTable PointBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def codes3132 : Array Nat := (wordBlock 8 60 0x900000009000000090000000000000000000000000000000081c3810981c3810981c3810981c3810900c3000000c3000000c3000000c30000 ++
      wordBlock 8 4 0x9).toArray
def d3132 : Chart :=
  let commands : Array Action := #[.empty, .directed (.low 1) (.low 4), .directed (.high 3) .zero, .directed .zero (.high 3)]
  ⟨[.tip,.tip,.run,.run,.mark,.mark],[2,14,49,49,14,14],(wordBlock 2 60 0x2020200000000dededede10101010 ++
      wordBlock 2 4 0x2).toArray.map (fun i => commands[i]!)⟩

def b3132_0 : List Nat := wordBlock 22 60 0x7a47a5e91257a1abde3609788575df09f75e9d5d2f6d7427a5ce465721071c841770a441c29016f7821bddf96e611db22686c08dd6f34c5a06e965c36555751366784d8da135dfc4d2271312f44aab91267744907c121c6c46af81034c83d4ec0f2e2c3c22a0e981c34ef28cf0c2332cf8ca5ba30d414b2e69289f349d8f12708889b36d26c79499c9e206a547cf8d1ea824784851243cc46b6f0b7af8248ae07cb781a7d6 ++
      wordBlock 22 40 0xdd29db74a49da491b64439d3bb074c747d31ca741bd6d06f1f3ac45c48c2b122ecc2b4270acffc233eb08cdcbc5722efae3bb557edc050af5baeb8be3ab82daa8568a8e982835c69f9e0a7e77c9f33be7ccb39e9dae7a72f934e22462fc8e897e357578cc74e30c4f8941e5f3ca5
theorem h3132_0 : d3132.checked b3132_0=true := by decide +kernel

def b3132_1 : List Nat := wordBlock 24 60 0x5d246c5d24265c389c5bc2bf5ba28c58aeeb58042f58036b57a84f5793a356ecbb56a1b3567c2f5656ab53fe5153b3495307c952e24552bcc1524c3551db8c51457c4ff4004fce7c4d66534d65c74cd55a4bcebe4bb4374b8eb34ac8224a79464a53c24a523a48baea486fe2484a5e4824da46adb54662ad463d294617a543340d430e8942933342482b418cdc411c50405b584010503feacc3fc5483e02de3ddd5a3b3fa83aa9983a33c639e8be393d3637db61 ++
      wordBlock 24 26 0xc8059fbea09fb74f31b2fff0aaa4b9a4627087a97787654a798e0576aedc7132ce6fa3d16452a263f7ae63aca662634662603662456a61a7b26159c261596e5f31965e507e5e2afa5e05765d94ea
theorem h3132_1 : d3132.checked b3132_1=true := by decide +kernel

def bad3132 : List Nat := (b3132_0 ++ b3132_1)
theorem ok3132 : d3132.checked bad3132=true :=
  (PointBits.Chart.checked_append _ h3132_0 h3132_1)

def codes3163 : Array Nat := (wordBlock 8 60 0x810081a3810981a30009008181818100a30009a3a32b09a3a32b090000000000000000000000000000000000000000000000000000000000000000 ++
      wordBlock 8 60 0xa3810981 ++
      wordBlock 8 8 0x0).toArray
def d3163 : Chart :=
  let commands : Array Action := #[.empty, .directed (.low 4) .zero, .directed (.low 5) (.low 1), .directed (.low 1) (.low 5), .directed .zero (.low 4)]
  ⟨[.tip,.tip,.mark,.mark,.mark,.mark,.mark],[2,14,14,14,14,14,14],(wordBlock 3 60 0x10470c6089240c16d16d1000000000000000000000000 ++
      wordBlock 3 60 0x70c ++
      wordBlock 3 8 0x0).toArray.map (fun i => commands[i]!)⟩

def b3163_0 : List Nat := wordBlock 23 60 0x4fd56c9f42b93a0c5a161174265ca84a6d509063a0eb2f41c0ee7ea330f88f79bbb46324158645abcc2ec0985451307ab260d6c4c0a6297e39c2ca0405919548751e10e04821ac8842d87084afa1075cc20b4ac3d20f8733868e5d191c800238c5d4714228d58c911727422760444aec8883a210c6f421382837e8d86f3eb0dbcf61a47ac3445d86734b0bb8bc1749a82e3d9055bbe0aa394151c4829e250523ca0a3844138de826de904b0f2 ++
      wordBlock 23 40 0x9d198735df8253002ca2a6d94148b27d3564a70c48a3e691356d22151a41c5b482f8690342d2053d21bab142348083e86106fa620d9f04114ae80f86afd4405d009b39f41573bf22dc6fd1af719b30b4f635508c65a0d8557b2e4f74594838a65df94b510287aaf505f3ca09fd93f9f327ef4e
theorem h3163_0 : d3163.checked b3163_0=true := by decide +kernel

def b3163_1 : List Nat := wordBlock 24 60 0x7554ae7553ea74241f74210f741f87741c7773ac9673ab0e73aa4a73a8c2720b6f7203c771cfb771cb1f71c68771ac7f6ff69a6b2fbe6b25ca6b114668edc068ac8f68a29b6885836876f7686dc7679e4b62f28062da0b62d0db61bf6d602bf16021e06017ec600d345fa1405f974c5f8c945d626c5ab2155a91ed5a71c55a519d5a044c59fb1c59e42459dc7c59bb9057ed2056c1f75279525271aa526a4752012150ef094f181b4eff9b4ef7f34ebf4b4eb7a3 ++
      wordBlock 24 40 0x98c55998afe998ac1598850992f2e092bd4892b974914e8c9085b28ffbe28fbb928fb9468fb6fa8fb4ae8c351f8c345b8c314b8c30878b74498a52c88a4ef48a3d5889e79889e30089d22889138488ae74887bec81f2e9818a1580d3cd80cf3580c915809e3580968d80937d80317d7fd9717558827557be
theorem h3163_1 : d3163.checked b3163_1=true := by decide +kernel

def b3163_2 : List Nat := wordBlock 24 60 0xbf3453bf338fbf307fbf2fbbba25fab90cfeb8d82ab8d766b8d456b8d392b5caeab5c7dab5c652b5c342b4540ab413bab40f22b3c649b390b1b38cddb33745b2b085b24555b24309b221f5b1977eab0238aa7b78aa1048aa0dfca9bbe7a8a2eba86e17a86d53a86a43a8697fa57fd7a57e4fa57d8ba57c03a3ea52a3aa02a3a56aa2b0dca12dc6a08440a01a98a01910a016c4a012f09e58889e55789e53f09e50e09b33429a86c59a5811995cf198f03998eded ++
      wordBlock 24 40 0xda975fda9513da6c7fda570fda533bda2c2fd610f0d6102cd60d1cd60c58d22cd8d1a308d162b8d1606cd15e20d15bd4cdf218cdf090cdefcccdee44cd1b14cbcebacaaf9ecaab06caa4e6ca7a06ca725eca6f4eca0d4ec9b542c6539bc65213c6514fc64fc7c384a0c15804c0ee5cc0ecd4c0ea88c0e6b4
theorem h3163_2 : d3163.checked b3163_2=true := by decide +kernel

def b3163_3 : List Nat := wordBlock 24 18 0xe50f13e4984ae49476e482dae42d1ae42882e417aae35906e2f3f6e2c16edfffaedffc9edffb16dff806dc2debdbff37dbcf97db0417
theorem h3163_3 : d3163.checked b3163_3=true := by decide +kernel

def bad3163 : List Nat := ((b3163_0 ++ b3163_1) ++ (b3163_2 ++ b3163_3))
theorem ok3163 : d3163.checked bad3163=true :=
  (PointBits.Chart.checked_append _ (PointBits.Chart.checked_append _ h3163_0 h3163_1) (PointBits.Chart.checked_append _ h3163_2 h3163_3))

end Seven.GateBits.Sparsebeta1betaPlan196
