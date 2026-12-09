module

public import Draft.Core.GatePointBits
public import Draft.Core.GateChunkBits

@[expose] public section

/-! # Single-request tests for the signed exterior colours -/

namespace Seven.GateBits.Sparsebeta1betaPlan8

open GateTable PointBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def codes344 : Array Nat := (wordBlock 8 60 0x650000006500000065000000000000000000000000000000000000c1a9c10dc1a9c10dc1a9c10dc1a9c10d00000000000000000000000000000000 ++
      wordBlock 8 4 0x650000).toArray
def d344 : Chart :=
  let commands : Array Action := #[.empty, .directed (.low 4) .zero, .directed .zero (.low 4), .directed (.high 3) (.low 3), .directed (.high 2) (.low 2)]
  ⟨[.tip,.tip,.run,.run,.mark,.mark],[2,14,49,49,14,14],(wordBlock 3 60 0x1001001000000000000004d14d14d14d1000000000000 ++
      wordBlock 3 4 0x100).toArray.map (fun i => commands[i]!)⟩

def b344_0 : List Nat := wordBlock 24 60 0x473236470cb246e72e4423be419ff3412f6740e45f40bedb3ecdce3d41363cf62e3cf4b63cd0aa3cab263a4fe63a2a623a04de39945236ba9e34950f3402ba31f10331ef7b31740e314a0229759a294302293ff229217b2185bb214306210e22210a4e21036a195327190e26190d6218a532111e47111d8311182710d88210a46208e8a308a46608a21a088ef6086c7200b48700b23b00a6bf009f17006ec2006d3a00665600628200461e0037920036ce003172 ++
      wordBlock 24 40 0x8625e98622d97e108a7e0d7a7df1097ded357dea257de6517dad0d75f67675dd3275dbaa758135757a796d9d9a6d87496d45996d44d56d3f796571ea654f59650ff55de9275ddb4a572e7a571f4d55d85754c703547bfb54567754558a5430f34fef4e4fc9ca4f593e4f0e3648af7448a8b3477d3e477a47
theorem h344_0 : d344.checked b344_0=true := by decide +kernel

def b344_1 : List Nat := wordBlock 24 53 0xc5df32c3e20ec3bc8ac34bfec300f6c3003dc1a231bd8265bd5ce1bd375dbccac2bcc6d1ba7329b8d5d6b788adb71821b6cd19b6a795b1ffa9b15ee1b0ee55b0a34db07fedb07dc9abfe49ab0f5eaae9daaac456aa53caa92312a51b0da4f589a484fda439f5a3a199a167d196ac1a968c99968bd5964df9964bad96458d9638898e8b228e7bd28e773a8e76768e56f58e18558e16cd864f698646f28632ed
theorem h344_1 : d344.checked b344_1=true := by decide +kernel

def bad344 : List Nat := (b344_0 ++ b344_1)
theorem ok344 : d344.checked bad344=true :=
  (PointBits.Chart.checked_append _ h344_0 h344_1)

end Seven.GateBits.Sparsebeta1betaPlan8
