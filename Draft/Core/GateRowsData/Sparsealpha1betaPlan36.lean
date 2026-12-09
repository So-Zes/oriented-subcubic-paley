module

public import Draft.Core.GatePointBits
public import Draft.Core.GateChunkBits

@[expose] public section

/-! # Single-request tests for the signed exterior colours -/

namespace Seven.GateBits.Sparsealpha1betaPlan36

open GateTable PointBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def codes1789 : Array Nat := (wordBlock 8 60 0xa10b0000a10b0000a10b0000a1000000a10000000000000000000000a10b0000a10b0000a10b0000a10b0000a1000000a10000000000000000000000 ++
      wordBlock 8 4 0xa10b0000).toArray
def d1789 : Chart :=
  let commands : Array Action := #[.empty, .directed .zero (.low 4), .directed (.low 4) .zero]
  ⟨[.tip,.mark,.run,.mark,.mark,.run],[2,14,49,14,14,49],(wordBlock 2 60 0x606060404000006060606040400000 ++
      wordBlock 2 4 0x60).toArray.map (fun i => commands[i]!)⟩

def b1789_0 : List Nat := wordBlock 24 60 0x5e57315e572a5e471d5e47165e04115e0403570be0570bbd56ebb856eb955665ae566592548b60548b444861094860f448463d484628482e03482dfc4712314712233d38613d385a39261739260238db0f38dafa381cf9381cf237ac6d37ac66375f16375f0f375f08375efa3728f33728de366d5f366d4a35bfca35bfa7359a46359a2335448635446334db9e34db8934db8234db7b34636e34634b341d30341d22341d0d341d0633c4e733c4e033545b335454 ++
      wordBlock 24 40 0xbd8610bd7060bd7052bd3b1dbd3b08ba6527ba6504ba44ffba44dcb9d1ccb9d1b7b51236b27abeb27ab7b27ab0b27aa2b16415b163ebb0f389b0f35fb0b678b0b663ae0a95ae0a6bad7485ad745baa1cc6a8abe7a8abbda88911a888e7a858cea858c0a35d9ba35d86a342cfa342baa33d88a33d81a100dc
theorem h1789_0 : d1789.checked b1789_0=true := by decide +kernel

def b1789_1 : List Nat := wordBlock 24 23 0xc5ce0ac5cdf5c5cdeec5cde7c42ea9c42e86c40925c40902c3d8e9c3d8c6c3b365c3b342c34abcc34ab5c1706ec17067c17060c17052bf3841bf382cbeed39beed24bd8625
theorem h1789_1 : d1789.checked b1789_1=true := by decide +kernel

def bad1789 : List Nat := (b1789_0 ++ b1789_1)
theorem ok1789 : d1789.checked bad1789=true :=
  (PointBits.Chart.checked_append _ h1789_0 h1789_1)

end Seven.GateBits.Sparsealpha1betaPlan36
