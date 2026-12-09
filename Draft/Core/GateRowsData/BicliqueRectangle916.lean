module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs004NSound
public import Draft.Core.GateRowsData.Hubs021FSound
public import Draft.Core.GateRowsData.Hubs414FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F916

def table : Masks.Tables := Masks.Tables.stored Hubs004N.chart Hubs021F.chart Hubs414F.chart
abbrev Covered := Masks.Cover ⟨2,686,2744⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x35675200b80e, 0x35647190aa03, 0x31d72100461c, 0x3558dbc07c1e,
   0x3558e411c606, 0x3548cb89224c, 0x2eb72300f255, 0x355722c8e440,
   0x6391971250e206, 0x2f879238820b, 0x35571ab8f00f, 0x35659244ce0e]

def area0 : Nat := 0x82828e2aec2bf3bfcaff9f3ae008d047ff3ffed4b35ce7ff1a8a710531c7fb3aa4bdb9ffa45a035d3d61ffce002fff7ff38020594f58fffbeee7f9dffe4308e5141b07fffbb9fff7fad020208039c5cf57ac7ffddba7fec5d54000ffde212fff7dffff335150003ffc420fffffff7aedc414000fefea92fefff89ffb37550003fdf800bfbffffe78cff54000fff5309fe7ffd9bd2310500037dd4c27ffdee779ccff54000fff9080feffffd

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x3528eba92207, 0x324793208203, 0x2f25c8f84208, 0x31c591c0980e,
   0x66319711100a01, 0x35481b8d527e, 0x34175a19020f, 0x32475a64f202,
   0x2e959274801c, 0x31d792e51c47, 0x2b94717c880b, 0x3368cb8cea3e]

def area1 : Nat := 0xc4d4000210accfda378cbff9f1a50003fc3ef0ffcbefbbf67c404000b62fbdf7f1374bff440002003fcbfd1c000debffe78e128c2ff2efc5ff0ffef3e07da500008c2b63ffc7ff2ffd1c664000ed2fb9bff3ff6bff9e3f600000008fe0000169a7f0ca184200003ed308494005b4ba862100292ff6ffd2231bfd6ffd8c200002ff00000000dfdbff600016507fcabd2ff99df4ffd89604401ffa2748de2b79bbef1690082ffec292569aff6

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x31b5f1d47c0b, 0x31c71aa8ea3e, 0x341719d4aa20, 0x352823a0e003,
   0x3246db448e1e, 0x31b571d4b00b, 0x3528cb2d5e3e, 0x35291ae8e206]

def area2 : Nat := 0xd014000e0974018862825c877c071867ca74014000b08761df61c2901825fad0a60bacfe1d4011a6068478242187815619f80e69958076090800000fe1fd871007887c424000cc37f8372080001a200008820fad9a67405000100496e00000243425601c0006018b608a60b60c036d03000049122005b02202fb350040001b526d89000240d006e0300006410da23280d81ba2f61c00076d85b006c0090fecdc8200006908a622982302409

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| (area1 ||| area2))

theorem complete : Covered exteriorArea :=
  (checked0.join (checked1.join checked2))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,0,4⟩ ⟨0,2,1⟩ true 1 &&& exteriorArea = Palette.area ⟨0,0,4⟩ ⟨0,2,1⟩ true 1 := by decide +kernel

end Seven.GateStar.Joint.F916

namespace Seven.GateStar.Bank

theorem r004021414 : AllLabels ⟨0,0,4⟩ ⟨0,2,1⟩ ⟨4,1,4⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs004N.fits Hubs021F.fits Hubs414F.fits Hubs004N.sound Hubs021F.sound Hubs414F.sound true 1 Joint.F916.selected Joint.F916.complete

end Seven.GateStar.Bank
