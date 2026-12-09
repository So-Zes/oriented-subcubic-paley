module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs001NSound
public import Draft.Core.GateRowsData.Hubs411FSound
public import Draft.Core.GateRowsData.Hubs450FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F543

def table : Masks.Tables := Masks.Tables.stored Hubs001N.chart Hubs450F.chart Hubs411F.chart
abbrev Covered := Masks.Cover ⟨2,686,2744⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x1761e87210, 0x1a33b12449, 0x3519e490f420, 0x2fa73330e66f,
   0x31d7a1942008, 0x32989c15a2b3, 0x326843d10464, 0x658f2761e8e672,
   0x1933b15682, 0x2ec71a48b239, 0x35182b893c20, 0x31d490f47801]

def area0 : Nat := 0xa222f8c1a032000146051b364000201010000f9f7fff8ebf700000000000077fe1df80fe03f7ec1fb77fee48140a742499ec01a35479223e7c5ab7cfddbfda3a63fffc9d9366ec02346fe7bfdebcbbf91067c891b706880be30680c8000518102cd9006c80436010367dffff72fdc00001880008d13f87ef66af2428705fddffb8085030d2b37fb3a69d5984c884396abb1b7701e0eeebb67337c39abdc8d1ff9bfffafaefe5d99fee74ef7

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x17628d2449, 0x2f5799e8ca0b, 0x308472084008, 0x353a94795620,
   0x33a7d3999e7a, 0x172248b218, 0x2d7653089210, 0x32e5dacc5002,
   0x31b8c2087a00, 0x33e974143004, 0x326662ad262f, 0x606e0411d0ae08]

def area1 : Nat := 0x8d362eede21f802054000186400001181000010b00d0b97ec00e9180b600000bef05ff00340003e0001a3e0256ba72c0590879020568b3343c0305dbf5227bffbf68c5ad0e1efc0210e001cf465600d06bf077670bfc03e46004be5a359911aad69916000884601075eb3402e5e0007490c42b581f368001bd1e87cf8f800068f83e321000a321e2c44015a2c5d7a806377f9410780005aff67d7e786c596187fefe2553e35768fd1bffa89

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x2d15d2ac2004, 0x182acd2408, 0x32d76398fa72, 0x32c4ea00e659,
   0x17ebb12449, 0x2f57a174a017, 0x32e612ed2404, 0x3569e494e420,
   0x192bb09210, 0x3263e9646c1e, 0x2ec32938821c, 0x2f4541848220]

def area2 : Nat := 0xbf7904b8f01e96000200081c1f00000122e01af3a0e5bdf7300580006c089760000000011b2806801b80fed9090818f1b8ff9d162dfba17b2c00036bbd1c1e0001f807d98034800304edf7886fedb990846020ebf2c7b0dfe002b35b4c03f9c3c000d62004e0001800428c001e7aca800000004006a6ff9fa04cdec01a766e01be380427400b746814680002ecd18cfbfdbab52627f111021656aafe780041f300f7f8b7324477bd02359ed

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0x5caae190401002, 0x2ec5224d2474, 0x33e899645c17, 0x310761bcca08,
   0x2f2729948e10, 0x32d8ec0d5c82, 0x32e7db91ae49, 0x1972ccb210,
   0x18ebd12610, 0x1762ac6210, 0x19f3f4e420, 0x1ab454f408]

def area3 : Nat := 0xfe7e68c017c0482004800b2000000000b80ee0330000c0a00a24005101c407401dfb00bdf1200000805a010080083f38fcfd13fff09ffe30a000830b000d1bfa0001ff09001428002487cfc00a24fc1602384091e203f8c820020001f8800a000046d8a00485ebf37f01d805d1a03ab401463c4a3bc046000004b9e240000000074a0020108919f8068015a303fdf76237e881dce06805689dff011800000ddb81602dfaf7ff48411b34680

theorem checked3 : Covered area3 :=
  Masks.Cover.packed hubs3 (by decide +kernel)

def hubs4 : List Nat :=
  [0x2f54d9e8400b, 0x33567ab52c92, 0x30379b90923d, 0x2af491ccae39]

def area4 : Nat := 0x81a400080037000002400003101a01790003400000000002a00f80000001a6ffe000680000039012c000fa001009c0001a40680044000700780000001920fb0002400c034200900000c00a805a4001d40020000000180000000000000000f00000000000000000000000000000000000000000000020c80000000017020000000000000000000004180000000003f760000000002440000000000034000000001c0000000000000d0000000

theorem checked4 : Covered area4 :=
  Masks.Cover.packed hubs4 (by decide +kernel)

def exteriorArea : Nat := ((area0 ||| area1) ||| (area2 ||| (area3 ||| area4)))

theorem complete : Covered exteriorArea :=
  ((checked0.join checked1).join (checked2.join (checked3.join checked4)))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,0,1⟩ ⟨4,5,0⟩ true 0 &&& exteriorArea = Palette.area ⟨0,0,1⟩ ⟨4,5,0⟩ true 0 := by decide +kernel

end Seven.GateStar.Joint.F543

namespace Seven.GateStar.Bank

theorem r001450411 : AllLabels ⟨0,0,1⟩ ⟨4,5,0⟩ ⟨4,1,1⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs001N.fits Hubs450F.fits Hubs411F.fits Hubs001N.sound Hubs450F.sound Hubs411F.sound true 0 Joint.F543.selected Joint.F543.complete

end Seven.GateStar.Bank
