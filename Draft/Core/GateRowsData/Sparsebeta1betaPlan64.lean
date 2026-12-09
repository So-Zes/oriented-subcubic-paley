module

public import Draft.Core.GatePointBits
public import Draft.Core.GateChunkBits

@[expose] public section

/-! # Single-request tests for the signed exterior colours -/

namespace Seven.GateBits.Sparsebeta1betaPlan64

open GateTable PointBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def codes1081 : Array Nat := (wordBlock 8 60 0x81c30000000081c381c30000810900000000000000000000000000000000 ++
      wordBlock 8 60 0x81c381090000810981c3810981c381090000810000008181000000000000000000000000 ++
      wordBlock 8 8 0x81c3000000000000).toArray
def d1081 : Chart :=
  let commands : Array Action := #[.empty, .directed (.low 4) .zero, .directed .zero (.low 4), .directed (.low 1) (.low 6)]
  ⟨[.tip,.tip,.mark,.mark,.mark,.mark,.mark],[2,14,14,14,14,14,14],(wordBlock 2 60 0xb00bb0900000000 ++
      wordBlock 2 60 0xb909b9b9080a000000 ++
      wordBlock 2 8 0xb000).toArray.map (fun i => commands[i]!)⟩

def b1081_0 : List Nat := wordBlock 23 60 0x4aaddc9328e1262c221d051439bee86c0a50d81321b02543604886c0850d81021b01f436038808e3cee5a79c9f2f348dde65ed0cc7dc418f6d42bb1fa53846499022131c9a25d55c4baab49755612eaaa25d5504baa9c9755212eaa22565b24ac1fc6910e8ccb7e176e182ecd884ef0809d95c133b822677004cedf899dbd133b742676dc4ceda899db410225220447c3e867879c9e0f39301c6fe0372838663860cc70217e1442e6ba85445a ++
      wordBlock 23 40 0x9cbc6339757e5f2524b44bb934573220ab64268ac7ac4d8c407b187a6630ee3c4bdfd850747058c8606737402b617f401cfb8561f2fabbde0a57bbe02f778bddf9873adb01749d8cdddb11b705a34887467e4c8ca986d8d31e31a292622056bf902d5c4a4ab338b540ed6a612454c11ba78cc4
theorem h1081_0 : d1081.checked b1081_0=true := by decide +kernel

def b1081_1 : List Nat := wordBlock 24 60 0x8b6ab18ad4a188c9018726f78706d18706cf8706cc8706cb8706c98706c78706c68706c5864f008461f183cbe18321f5818398815fc57fe9387ed1f07ddb657d307f7cfae97cfae87cfae77cfae57cfae47cfae37cfae27cfadf7b832575c74774a3ae73ef0f72e0b1724bfe72344f6c183f6a0c6668de0668b40464fb6a618b1d609e6e5fe9155fa8c55edf055edd615edc8f5e06bd5cc6895a21e95a188b585ed652ed6551c144514d9e4f088c4e9d5c4e5fd5 ++
      wordBlock 24 40 0xa8c6b5a6618ea53d23a53c51a53aada2471fa111dca111d7a0a6a7a07bcb9fd0e79d88e39d88119d866d9b2fd69b20669a3d2299f44696f90e96b8c296b8bf96b8be96b8bd96b8bc96b8ba96b8b996b8b895998b9543c69417a6938199915cbf915cbc90d16490309d8edb378e6b6b8e6a998e68f58b7269
theorem h1081_1 : d1081.checked b1081_1=true := by decide +kernel

def b1081_2 : List Nat := wordBlock 24 55 0xe49bd1e499cbe36f5be36d7fe263b3e14c70df7569dc5c39dc5a33dad9b7da9a5ada996cd9178cd85fc0d41ca1d41a9bd37085d2f02bd2ee4fcf0ba5cb7a5ccab093caaeb7ca1b2aca1a3cc7f5ffc6d6cbc428c6c270fbc26f1fc1db92c1daa4bfc11dbca7f1bb5dd9bb5bd3b99bfab99b0cb8440bb45f39b43f11b3dd02b39cb2b2fd81b292e8b25d50b1bc88b11992aece38ad9532ad20e1ab9444ab1ef9ab1ef3aa9e53
theorem h1081_2 : d1081.checked b1081_2=true := by decide +kernel

def bad1081 : List Nat := (b1081_0 ++ (b1081_1 ++ b1081_2))
theorem ok1081 : d1081.checked bad1081=true :=
  (PointBits.Chart.checked_append _ h1081_0 (PointBits.Chart.checked_append _ h1081_1 h1081_2))

end Seven.GateBits.Sparsebeta1betaPlan64
