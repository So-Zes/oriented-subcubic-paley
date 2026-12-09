module

public import Draft.Core.GateRowsData.BicliqueRectangle2676Chart

@[expose] public section

/-! # Independent joint-mask checks on common hub triples -/

namespace Seven.GateStar.Joint.F2676

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs8 : List Nat :=
  [0x69f147b3c1946b200641e0c, 0x67f2f923b5aa642705c260d, 0x6750e6bb358a8e319384c0c, 0x67f2284ba5aa99471b8c84e,
   0x687107f3594098441748e32, 0x6872a9233974813c998c645, 0x683246b315729e3594c9c47, 0x69ede6327d20792007c1609]

def area8 : Nat := 0x80000000000000000400000000000200020016000130000001000000000001000040000000000018

theorem checked8 : Covered area8 :=
  Masks.Cover.packed hubs8 (by decide +kernel)

def hubs9 : List Nat :=
  [0x6712980be5e4ce5c1e0441d, 0x69f13873798c8f20074180b, 0x69b2984b699ab447074160a, 0x6710f7534d3a994709c3a0c,
   0x643076b27d02642a874360a, 0x613006dad522652a8b43a09, 0x68f047bb3d9289240b43a1b, 0x6450f6eb196290319005209]

def area9 : Nat := 0x200001001000000000000000280002004800000000000000

theorem checked9 : Covered area9 :=
  Masks.Cover.packed hubs9 (by decide +kernel)

def hubs10 : List Nat :=
  [0x66b017b3c93a95439a03a1b, 0x6913587b1582b92e9286e09, 0x69137923adacb94a1708e09, 0x69f2b90c3d3c812b900280a,
   0x66b0f7c34580ba401f44214, 0x69f3c89bcd9ec04c910420a, 0x60edd68a5522782a8882c0a, 0x6892b90a5cfe6c2a914320a]

def area10 : Nat := 0x820000000000000000800000000400000220040200

theorem checked10 : Covered area10 :=
  Masks.Cover.packed hubs10 (by decide +kernel)

def hubs11 : List Nat :=
  [0x64f007c3619aba419e45614, 0x678f77933944992910c4a21, 0x690f76aae92879371a0560a, 0x6912990c2d8ab4539544c0b,
   0x665218ba951a652a93c3c1b, 0x6712f80bc9b4c65c9e04a22, 0x608f86fb5962903211c6a0c, 0x689097c3c98c8f431303a0c]

def area11 : Nat := 0x4000000000000002000080408100000000100400

theorem checked11 : Covered area11 :=
  Masks.Cover.packed hubs11 (by decide +kernel)

end Seven.GateStar.Joint.F2676
