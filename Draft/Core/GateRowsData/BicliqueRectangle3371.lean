module

public import Draft.Core.GateJointLabels
public import Draft.Core.GateRowsData.P0FW1
public import Draft.Core.GateRowsData.P1FW49
public import Draft.Core.GateRowsData.P2FW1
public import Draft.Core.GateRowsData.P3FW1
public import Draft.Core.GateRowsData.P3NW98
public import Draft.Core.GateRowsData.P4FW686
public import Draft.Core.GateRowsData.P4NW49
public import Draft.Core.GateRowsData.P5FW1

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F3371

def V0 : Projection := ⟨P3NW98.weights,P4NW49.weights,P5FW1.weights⟩
theorem fits0 : V0.Matches ⟨3,4,5⟩ true :=
  ⟨P3NW98.correct,P4NW49.correct,P5FW1.correct⟩

def V1 : Projection := ⟨P3FW1.weights,P3FW1.weights,P0FW1.weights⟩
theorem fits1 : V1.Matches ⟨3,3,0⟩ false :=
  ⟨P3FW1.correct,P3FW1.correct,P0FW1.correct⟩

def V2 : Projection := ⟨P4FW686.weights,P1FW49.weights,P2FW1.weights⟩
theorem fits2 : V2.Matches ⟨4,1,2⟩ false :=
  ⟨P4FW686.correct,P1FW49.correct,P2FW1.correct⟩

def table : Page := chart 98 1 V0 V1 V2
abbrev Covered := Claim table (mask 98) (mask 9604)

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x5c55208af11a3c, 0x55d40a941d6038, 0x418aaa941d6038, 0x5c68ba941d6038, 0x5500947c1d6038, 0x844ea730f4edda3c, 0x55c0c47c1d6038, 0x4dcaea941dc238, 0x4fa0ca94256038, 0x4910397a3d6038, 0x5aa0c47c1d6038, 0x83c131b72ab91a3c, 0x636ada93b42438, 0x82dcc8ba9c1d6038, 0x47d2faa20ca803, 0x5943caa20ca803, 0x4023e549d63003, 0x634e33aaf2a23c, 0x419525a41e763e, 0x6061a47af02438, 0x8795ce3a92d20e38, 0x574ada941dc238, 0x83cac7d97c896038, 0x5540ca94256038, 0x558e3a94256038, 0x83c16d047c1d6038, 0x418aa779156803, 0x6a295681ee3003, 0x811503e8d1eddc05, 0x47895aa210a803, 0x4769777a0ca803, 0x9de0675563bca803, 0x4e23aaa4256803, 0x478e1554c21205, 0x48a95681ee3003, 0x55e3e563bca803, 0x82c7a22563bca803, 0x5a295aa20ca803, 0x51efba8a0ca803]

def area0 : Nat := 0x3ffffffffffffffffffffffff

theorem checked0 : Covered area0 :=
  packed hubs0 (by decide +kernel)

theorem complete : Covered (mask 98) := by
  have covers : area0 = mask 98 := by decide +kernel
  exact covers ▸ checked0

end Seven.GateStar.Joint.F3371

namespace Seven.GateStar.Bank

theorem r345330412 : AllLabels ⟨3,4,5⟩ ⟨3,3,0⟩ ⟨4,1,2⟩ :=
  Joint.of_claim Joint.F3371.fits0 Joint.F3371.fits1 Joint.F3371.fits2 Joint.F3371.complete

end Seven.GateStar.Bank
