module

public import Draft.Core.GateMaskRectangles
public import Draft.Core.GateRowsData.P0FW14
public import Draft.Core.GateRowsData.P0NW28
public import Draft.Core.GateRowsData.P1FW1
public import Draft.Core.GateRowsData.P1FW14
public import Draft.Core.GateRowsData.P1NW14
public import Draft.Core.GateRowsData.P3FW1
public import Draft.Core.GateRowsData.P3FW14
public import Draft.Core.GateRowsData.P4FW1

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F1369

def V0 : Projection := ⟨P0NW28.weights,P1NW14.weights,P1FW1.weights⟩
theorem fits0 : V0.Matches ⟨0,1,1⟩ true :=
  ⟨P0NW28.correct,P1NW14.correct,P1FW1.correct⟩

def V1 : Projection := ⟨P3FW14.weights,P1FW1.weights,P3FW1.weights⟩
theorem fits1 : V1.Matches ⟨3,1,3⟩ false :=
  ⟨P3FW14.correct,P1FW1.correct,P3FW1.correct⟩

def V2 : Projection := ⟨P1FW14.weights,P0FW14.weights,P4FW1.weights⟩
theorem fits2 : V2.Matches ⟨1,0,4⟩ false :=
  ⟨P1FW14.correct,P0FW14.correct,P4FW1.correct⟩

def table : Masks.Tables := ⟨V0.view,V1.view,V2.view⟩
abbrev Covered := Masks.Claim ⟨28,14,196⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x82cec38, 0xab92238, 0x83eaa38, 0x836a275, 0x821583e, 0x8323ca9, 0x81d583e, 0x83aa275]

def area0 : Nat := 0x9efabfa16d05b48a6b7ff2da229a16d0020dfffbfb3ff03b84d852f949042088a697fd2da000000002084d872fb3ff13f9

theorem checked0 : Covered area0 :=
  Masks.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x9ae363e, 0xaad223c, 0xacdc675, 0x832303c, 0x87aaa38, 0x838e43e, 0x83d5438, 0x844e438]

def area1 : Nat := 0x96c7ffdfff7ffd8007ffdedb7b6d3fe0b6816c310dfff60851ef3b6dc63cbea3ff3ffdfff7b6d2da0ffc1ee310ddefc082

theorem checked1 : Covered area1 :=
  Masks.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0xb8ceeae, 0x81ea275, 0x84caaaa, 0xaba3a3c, 0x929c2aa, 0xac12238, 0xab2363e, 0x81dc671]

def area2 : Nat := 0xcf73adaf59f9c6fffeebfa41befbf39f8c6befe29806129862ab2bbeffffce7b69ffef4712ebbf39f8c6bcbfbfc0612886

theorem checked2 : Covered area2 :=
  Masks.packed hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0x8988e75, 0x8455071, 0x952a403, 0xba5583e, 0xc74aaaa, 0x901cc03, 0xa4dcc03]

def area3 : Nat := 0xff5ec03775bfd77b5ffd7fb5c8027f5fed7b45d6d3775bfd7b00ec03b00fed3ff5ff57fb4ee935947ed3b45d6d30002d17

theorem checked3 : Covered area3 :=
  Masks.packed hubs3 (by decide +kernel)

theorem complete : Covered (mask 392) := by
  have covers : ((area0 ||| area1) ||| (area2 ||| area3)) = mask 392 := by decide +kernel
  intro x y z hx hy hz bit
  rw [← covers] at bit
  exact (Masks.Claim.join (D := ⟨28,14,196⟩) (T := table) (a := (area0 ||| area1)) (b := (area2 ||| area3)) (Masks.Claim.join (D := ⟨28,14,196⟩) (T := table) (a := area0) (b := area1) @checked0 @checked1) (Masks.Claim.join (D := ⟨28,14,196⟩) (T := table) (a := area2) (b := area3) @checked2 @checked3)) hx hy hz bit

end Seven.GateStar.Joint.F1369

namespace Seven.GateStar.Bank

theorem r011313104 : AllLabels ⟨0,1,1⟩ ⟨3,1,3⟩ ⟨1,0,4⟩ :=
  Masks.direct Joint.F1369.fits0 Joint.F1369.fits1 Joint.F1369.fits2 Joint.F1369.complete

end Seven.GateStar.Bank
