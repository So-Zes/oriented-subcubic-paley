module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs001NSound
public import Draft.Core.GateRowsData.Hubs044FSound
public import Draft.Core.GateRowsData.Hubs250FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F142

def table : Masks.Tables := Masks.Tables.stored Hubs001N.chart Hubs044F.chart Hubs250F.chart
abbrev Covered := Masks.Cover ⟨2,196,2401⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x3528db8d5271, 0x308711845006, 0x3468e1c4c203, 0x31671a44980d,
   0x344692a8b02f, 0x675197135cc250, 0x6aad463adca205, 0x62caa451bca03c,
   0x602f0519541c07, 0x3368e264fc3f, 0x31971aa4ea05, 0x3558db80e003]

def area0 : Nat := 0x87e8000b08edfe0003f7fb74f5d0e59edfeffecf57fffebdf87e80000002dff0c66bfd2fee1c8a484dff8f64ad4cffebff

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x3466aadcf237, 0x33d7ebc8ce53, 0x31970264e03c, 0x354a43fdc0a9,
   0x67b165b9148013, 0x31979398d406, 0x354801e09a26, 0x31c5728d0030,
   0x3528caa8e205, 0x319712a8e038, 0x3523c1604605, 0x3548c9d4781f]

def area1 : Nat := 0x90ac000b18d65149f44bcc8fa066d095277127baec389bea3231001020096f51ad55ffab7929457d169c73fdac4b9e96b5

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x31971aa8e20d, 0x354712a87c13]

def area2 : Nat := 0x26c0c70000000000000077d80422000d7004618cc0608048

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| (area1 ||| area2))

theorem complete : Covered exteriorArea :=
  (checked0.join (checked1.join checked2))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,0,1⟩ ⟨0,4,4⟩ true 1 &&& exteriorArea = Palette.area ⟨0,0,1⟩ ⟨0,4,4⟩ true 1 := by decide +kernel

end Seven.GateStar.Joint.F142

namespace Seven.GateStar.Bank

theorem r001044250 : AllLabels ⟨0,0,1⟩ ⟨0,4,4⟩ ⟨2,5,0⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs001N.fits Hubs044F.fits Hubs250F.fits Hubs001N.sound Hubs044F.sound Hubs250F.sound true 1 Joint.F142.selected Joint.F142.complete

end Seven.GateStar.Bank
