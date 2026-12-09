module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs035NSound
public import Draft.Core.GateRowsData.Hubs113FSound
public import Draft.Core.GateRowsData.Hubs444FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F2576

def table : Masks.Tables := Masks.Tables.stored Hubs035N.chart Hubs113F.chart Hubs444F.chart
abbrev Covered := Masks.Cover ⟨7,196,2744⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x16a308d451, 0x3156e228c217, 0x1a33718624, 0x188350d451,
   0x3368aa40a028, 0x34e4d9841e0a, 0x2fd519846027, 0x33685becc651,
   0x2d65ca18f22f, 0x2f24d8d86618, 0x1a7400c210, 0x182b70c228]

def area0 : Nat := 0xd6af38b7eadde59dad7bdbe7a7fb7ef759bdeaff9f300ffe9d6af38b7eadcc19dad729be7a7697aa759bdeaff8f300ffe996af6c92da3def1da53fd263a7f93ef198b558c90c0003febd6af7c96fabfdb3fed7fbbe7affb6aabd9b5fadf9b0003febd68f6cb7fadde71dad7fdae5a7fb3ef40825fadf97300ffebd6af6c96fabfdb3fed7fbae7affb2aa998b5fadf9b0003feb96af7cb3faded3bfed7ebbe7affb7aaf59bd5aff8f300ffeb

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x34e79200420f, 0x18b3c8aa18, 0x2fd519845c29, 0x3366bb193630,
   0x186b29468a, 0x33e76238a248, 0x14e9e4aa30, 0x2dc61974a628,
   0x33a64228300f, 0x2c85ca388e2f, 0x2d4619a86a1b, 0x307590d46430]

def area1 : Nat := 0xf0acc93a42bfbbca6ff33f34c492beec000ca2dc17f76c8023088c922409db3884bfa3f34c4923c8c000800dc877748802d02f105f63f699ca6fd97d34d08796f5611ca2f197f76c000f66d453e42bf9b1245519bf6d453b6ed3198005d1ff768c125087195761fdb9880cb285f6d0972c81319800b10d77480009661c52c4236991a42597374545096f56110000010f768410d6cd4d16403db9da6cb28ef654d12c81319ca2c108f74c410

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x34684238ae43, 0x3367eb3d8027, 0x34682370c22c, 0x33633194aa30,
   0x34179204ca55, 0x18aaec8018, 0x1a33314628, 0x186bd14686,
   0x34c6a11c401e]

def area2 : Nat := 0x2100002410004001008400200000010000021000820000000a96600371a7d6b0b49c412ae00000308210bb6dea30020000a9660037186c630b48c412ac00000308210bb6cea300000003101643710c4411104c404301441010040121016c35004401e63ff4f739ec235b16ec76da1441221c401fa3de61ad2790fee6f94b30afd2b0b4be432de0000020c210ba6de61ad2790bd035005723f5095a15085402140122180004a110015024405

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| (area1 ||| area2))

theorem complete : Covered exteriorArea :=
  (checked0.join (checked1.join checked2))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,3,5⟩ ⟨1,1,3⟩ true 1 &&& exteriorArea = Palette.area ⟨0,3,5⟩ ⟨1,1,3⟩ true 1 := by decide +kernel

end Seven.GateStar.Joint.F2576

namespace Seven.GateStar.Bank

theorem r035113444 : AllLabels ⟨0,3,5⟩ ⟨1,1,3⟩ ⟨4,4,4⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs035N.fits Hubs113F.fits Hubs444F.fits Hubs035N.sound Hubs113F.sound Hubs444F.sound true 1 Joint.F2576.selected Joint.F2576.complete

end Seven.GateStar.Bank
