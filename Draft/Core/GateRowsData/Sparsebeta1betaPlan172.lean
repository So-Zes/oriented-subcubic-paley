module

public import Draft.Core.GatePointBits
public import Draft.Core.GateChunkBits

@[expose] public section

/-! # Single-request tests for the signed exterior colours -/

namespace Seven.GateBits.Sparsebeta1betaPlan172

open GateTable PointBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def codes3009 : Array Nat := (wordBlock 8 60 0x81a3812b00a3000981a38109008100818181818100810081000000000000000000000000000000000000000000000000000000000000000000000000 ++
      wordBlock 8 60 0x81a3812b ++
      wordBlock 8 8 0x810000000000).toArray
def d3009 : Chart :=
  let commands : Array Action := #[.empty, .directed .zero (.low 4), .directed (.low 4) .zero, .directed (.low 1) (.low 5), .directed (.low 5) (.low 1)]
  ⟨[.tip,.tip,.mark,.mark,.mark,.mark,.mark],[2,14,14,14,14,14,14],(wordBlock 3 60 0x2cc0c22ca041249041000000000000000000000000000 ++
      wordBlock 3 60 0x2cc ++
      wordBlock 3 8 0x8000).toArray.map (fun i => commands[i]!)⟩

def b3009_0 : List Nat := wordBlock 22 60 0xabf982a91daaa2162a6850a7490297e08a5d98293c30a3a0ae8e457a3882e8e08396563e4d55a91592e307b7813b9e03c8780dfbdfb8d77e96cdf22c77c7bcde8cb778daf9df6a775825dd1556737ef9cca8770d1ddb9e676d81b1b486e6c215dad38c69c91d9dc37671b1d9a2d465189d933c764bcbd8b0175c41316cffc5b3ce16cc285b2d91460c44f86b1293413f4b48fd0863f38e8fcbee3661b8c4c262e07b4a7e7a ++
      wordBlock 22 40 0xd9d3cf60a87d820ef5bf6fd67d1f57477d557c34de67d1215f3b247cc70df2f9dccbc55f28627c93f932259fc7c05f1c5fbc7089f15a07c4736311530c36c03044f0bebb82f18d0bb0622e82c0b9f8a2e0cb8b7b2c2da188b584e2d56a0b30242c7e26b0aa02be5caaf5302b9470
theorem h3009_0 : d3009.checked b3009_0=true := by decide +kernel

def b3009_1 : List Nat := wordBlock 23 60 0xb26d176281eec3b2fd8728bb014d75dd16eba45bd6de4badb7ff5920eead915d51c1ba90c1750e8329f7fdd3c51ba6b3d74b0f6e94cdfd295eba45b9745e6768bba8d17505a2e5733cfce67703e4e754c9c69f937cbc6612a2cb5c1c93772926df024daba49b3ec90d8a519a3e2314c146095a8a53690f6c82147d93d8afd79cfbcf13e09e19eabba6f5765dd2ebee49d4278ba763d71f1aee18b1dc011fb7ccb76f4536de7b1db9b53b6a097 ++
      wordBlock 23 40 0xd94b0db03ddb5bcb36b252ed63b0dab8d5b5155c6a1858d42781a652a34c0c268fe98d1f589a1a2233e93c673c68cd4cb19841232e3b7e57a38c9c8519138631dc0463a298c643f18c3e6318580628be8c1d83b82af3705584e0a7f9c14e6b7f7792f5e3e5e86e4bc792b76f5f6e77ca59cc9b
theorem h3009_1 : d3009.checked b3009_1=true := by decide +kernel

def b3009_2 : List Nat := wordBlock 24 60 0xa3ebda9bac3a9b15669a801a98bdea984e229827da96fbba96c62295cf9a95398a94a37a92f5f08b42858a1419897e0988e7f987cefd87bbd98725c986e579868fb985f9a98437798276a981490180b479801e697f8f3d7f88597ef2497dc6297d30197d0ff17c9a0979e15b78c09e78080a777a9977650b775a4475acba7493e77409fe72c3fe72bc5672822671ec1671560670bff67068ae7029e670254e6f93d66efdc66eb12b6e67b66dd1a66d7be66d3b96 ++
      wordBlock 24 40 0xe299bbe229f3e203abe0d78be0a1f3dfab6bdf155bde7f4bdcbc2bdb8e83daf9fbda63ebd9d4bfd9cddbd937cbd80babd7759bd75573d6df8bd30620ce4f80cce950cbbae4cb24d4ca8ec4c975c8c962a4c8cc94c88c44c83684c7a074c5de44c1e3dbbf888bbb8826b63ab2b45592b3c959b2b149aa7c3c
theorem h3009_2 : d3009.checked b3009_2=true := by decide +kernel

def b3009_3 : List Nat := wordBlock 24 3 0xe5880be4f137e45beb
theorem h3009_3 : d3009.checked b3009_3=true := by decide +kernel

def bad3009 : List Nat := ((b3009_0 ++ b3009_1) ++ (b3009_2 ++ b3009_3))
theorem ok3009 : d3009.checked bad3009=true :=
  (PointBits.Chart.checked_append _ (PointBits.Chart.checked_append _ h3009_0 h3009_1) (PointBits.Chart.checked_append _ h3009_2 h3009_3))

end Seven.GateBits.Sparsebeta1betaPlan172
