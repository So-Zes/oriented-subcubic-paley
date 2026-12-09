module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs004NSound
public import Draft.Core.GateRowsData.Hubs120FSound
public import Draft.Core.GateRowsData.Hubs315FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F990

def table : Masks.Tables := Masks.Tables.stored Hubs004N.chart Hubs120F.chart Hubs315F.chart
abbrev Covered := Masks.Cover ⟨2,686,686⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x175ae51c47, 0x199c219e1c, 0x1aa3b96440, 0x17b3911c14,
   0x158a40dc0e, 0x198ae51c0f, 0x194489d64e, 0x1a0c11d61e,
   0x148200a82d, 0x195238aa05, 0x17cbb16477, 0x183b456275]

def area0 : Nat := 0xf6a459ffb7d1ebdfac4ef1bbddff3e6cb9f3e0feff37647ff3e9479f9e7ffcf9e5c8d7be5fdfb9e6cfd707af7ef333cbff3674f9b2e7cf9b326cd98007e7eb163f5cb573e5c30306481f7ae599332c18bdbeccdd1ffe5ebd6a54a8d7255a8d73d4ef97af4a9d2ab4cbd7af5cf5fad4ebd1bc7a9d2255a95e395eb97af7ef9e2378956a358e523d5ab163d78b56a55a95e397ab13a742b10a35c940a14c911a27ebd9be7a8deac183969c02b

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x19f41d6a8e, 0x1a93b96440, 0x32b911543c05, 0x1469603e00,
   0x197ac0e414, 0x199c650054, 0x1843b9d07f, 0x155a54b021,
   0x199495d6b0, 0x183200a853, 0x194bc08a01, 0x172339225a]

def area1 : Nat := 0x880028c4337400542032304012224e39180003912f9c0e7460088002060000e10367009d1a000031b2cbdc023008c1a2460100046011a34044263239fb80000000000003840d9d3274ec88938e4727504449c70318025c7063d087dfaef9b8e847ef7668f881a7c5800000000000191a1a31f8f45fef9f3f3cfca971c38d1a3f78b003c40d1e2df1a3e3079f04280060030702f77c68f7e7f7ab344c921148c580060008217be78f9ea47ef

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x19448a3a14, 0x1843c0941c, 0x14aa44b039, 0x166ac8a848,
   0x17b238420b, 0x1802c91a77, 0x178ad4ee72, 0x1792548e03,
   0x1a0359288e, 0x1a0481d4b5, 0x183ba16a91]

def area2 : Nat := 0x767d23006480887c2012418b102f7cc848c1c91b3a7cbd3163c78d1e7e78f047ce1f3e7cf923c105192e201161a3c7461c48f983e7cd9b1e3460e1c3810d1a000001200b0f0028d833640bd63200300210ef990b000c183008d180000228000002050081122068808044011a300000234c0d38243033a147193c542053214e8f2a540891a7448604502022058a0002400140a1008d12304880808a8d0874f14183488d3814001100468c000

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| (area1 ||| area2))

theorem complete : Covered exteriorArea :=
  (checked0.join (checked1.join checked2))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,0,4⟩ ⟨1,2,0⟩ true 1 &&& exteriorArea = Palette.area ⟨0,0,4⟩ ⟨1,2,0⟩ true 1 := by decide +kernel

end Seven.GateStar.Joint.F990

namespace Seven.GateStar.Bank

theorem r004120315 : AllLabels ⟨0,0,4⟩ ⟨1,2,0⟩ ⟨3,1,5⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs004N.fits Hubs120F.fits Hubs315F.fits Hubs004N.sound Hubs120F.sound Hubs315F.sound true 1 Joint.F990.selected Joint.F990.complete

end Seven.GateStar.Bank
