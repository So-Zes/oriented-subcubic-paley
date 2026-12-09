module

public import Draft.Core.GateMaskRectangles
public import Draft.Core.GateRowsData.P0FW196
public import Draft.Core.GateRowsData.P0NW2
public import Draft.Core.GateRowsData.P1FW14
public import Draft.Core.GateRowsData.P1NW1
public import Draft.Core.GateRowsData.P3FW1
public import Draft.Core.GateRowsData.P4FW1

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F3

def V0 : Projection := ⟨P0NW2.weights,P0NW2.weights,P1NW1.weights⟩
theorem fits0 : V0.Matches ⟨0,0,1⟩ true :=
  ⟨P0NW2.correct,P0NW2.correct,P1NW1.correct⟩

def V1 : Projection := ⟨P0FW196.weights,P1FW14.weights,P4FW1.weights⟩
theorem fits1 : V1.Matches ⟨0,1,4⟩ false :=
  ⟨P0FW196.correct,P1FW14.correct,P4FW1.correct⟩

def V2 : Projection := ⟨P1FW14.weights,P4FW1.weights,P3FW1.weights⟩
theorem fits2 : V2.Matches ⟨1,4,3⟩ false :=
  ⟨P1FW14.correct,P4FW1.correct,P3FW1.correct⟩

def table : Masks.Tables := ⟨V0.view,V1.view,V2.view⟩
abbrev Covered := Masks.Claim ⟨2,196,196⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x9c87830, 0xae4206a, 0x9c81051, 0xa8c7218, 0x9a8a228, 0x841d451, 0x8e5a828, 0xa6d1461]

def area0 : Nat := 0x77d9b79e59dcdf6793dfb730c860e7bdcdb77fcc310001bfff7fbdebfff7cdfffffffff37fefff7ff8fafffc4c0c36fd6b

theorem checked0 : Covered area0 :=
  Masks.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x989e818, 0x924d430, 0x8f9a828, 0xa88f028, 0x8c66c18, 0x931a828, 0x9a8a218, 0x8d14428]

def area1 : Nat := 0xe986eff67b7f7fb9ac950bff2eff24def7b0000000efb6e6b04a4109abb5969398dbf9f7f8aef6bf5def25a38e31250109

theorem checked1 : Covered area1 :=
  Masks.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x8d68818, 0x930d428, 0xa8d1451, 0x8c68818, 0x8fd3628, 0x8214631, 0x8bd4631, 0x995e818]

def area2 : Nat := 0xedbc058ed37fffbdefbfdfff884eeffff7fa92e198edbc0002da04d2fe7cf6b3da4bed3fba56b2da0f6b0614ce46dbcc53

theorem checked2 : Covered area2 :=
  Masks.packed hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0x9b8c218, 0x9253628, 0x8c62a30, 0xc54ea31, 0x8d26c18, 0x8714631, 0x9bca218, 0x9887218]

def area3 : Nat := 0xf8edf79fdd7fffa9cabfafffdf71fefebfb884beffddee0086d94b606915a430900bf80b282406fdc2400000bfa0001b65

theorem checked3 : Covered area3 :=
  Masks.packed hubs3 (by decide +kernel)

def hubs4 : List Nat :=
  [0x9e9a828, 0x8221a61]

def area4 : Nat := 0xa6a31d0003bdfa5acb780de29cf2b4b3790000a78000239b

theorem checked4 : Covered area4 :=
  Masks.packed hubs4 (by decide +kernel)

theorem complete : Covered (mask 392) := by
  have covers : ((area0 ||| area1) ||| (area2 ||| (area3 ||| area4))) = mask 392 := by decide +kernel
  intro x y z hx hy hz bit
  rw [← covers] at bit
  exact (Masks.Claim.join (D := ⟨2,196,196⟩) (T := table) (a := (area0 ||| area1)) (b := (area2 ||| (area3 ||| area4))) (Masks.Claim.join (D := ⟨2,196,196⟩) (T := table) (a := area0) (b := area1) @checked0 @checked1) (Masks.Claim.join (D := ⟨2,196,196⟩) (T := table) (a := area2) (b := (area3 ||| area4)) @checked2 (Masks.Claim.join (D := ⟨2,196,196⟩) (T := table) (a := area3) (b := area4) @checked3 @checked4))) hx hy hz bit

end Seven.GateStar.Joint.F3

namespace Seven.GateStar.Bank

theorem r001014143 : AllLabels ⟨0,0,1⟩ ⟨0,1,4⟩ ⟨1,4,3⟩ :=
  Masks.direct Joint.F3.fits0 Joint.F3.fits1 Joint.F3.fits2 Joint.F3.complete

end Seven.GateStar.Bank
