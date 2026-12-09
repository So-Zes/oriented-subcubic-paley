module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs034NSound
public import Draft.Core.GateRowsData.Hubs443FSound
public import Draft.Core.GateRowsData.Hubs452FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F2490

def table : Masks.Tables := Masks.Tables.stored Hubs034N.chart Hubs443F.chart Hubs452F.chart
abbrev Covered := Masks.Cover ⟨2,196,33614⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0xd3a1adc6926cd05f, 0x1a7455b6c3361884c10, 0x1a6bf5b8d4338dc4010, 0x19cc5598c351a48f428,
   0x1a6c2da8c3338b03e16, 0x19b42d8ebf379442608, 0x1a331d7e8a350dc2008, 0x1a7455b6c3310bc4c17]

def area0 : Nat := 0x411000200300001dc0002002000004017400dc411b44500004110002003000037b00a68420000040187c24b0026415

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x19a3f5b8d43d19cc258, 0x1a74da4ad24da0cfe26, 0x34585b19145f248b43a0d, 0x1a24ba1b0269a80be28,
   0x1a6c8e290b6d9a8c213, 0x1a6c45fedb35184300e, 0x1a54459ca33419cc251, 0x1a751628db59a88da30]

def area1 : Nat := 0x29602940c30000000030809002b00900248210000000000008ae00004b431f000010a0848000000412c8088

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x1a33f5a8672f9346c30, 0x1a6d126b156e2891461, 0x18ab7144672f9006e2c, 0x1a537146692f8bc4c07,
   0x1a33c1b89a451a8b237, 0x1a6b71368a400dc581a, 0x19b42db8cf339845a27, 0x185bd17693351445018]

def area2 : Nat := 0x40042280000848000000006d086200010594905124048002808e0a420001451000000008a8000410400029a0a682089231

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0x1a24559cc851228ce61, 0x1a2401b8c74da288a32, 0x19ecda1ad24d9a0a226, 0x19b4458ec35f9b89831,
   0x1a33d99ec3431043e18, 0x19bc55fac461a8cce17, 0x1a6be5b8a31b8a01208, 0x34e9bc01b4b54a19c2e10]

def area3 : Nat := 0x200890fc0020010411802a001902c80200000000000000000102141000210000000c035005c104001

theorem checked3 : Covered area3 :=
  Masks.Cover.packed hubs3 (by decide +kernel)

def hubs4 : List Nat :=
  [0x34d7eb5100671b8b42608, 0x188bf58ec145134401b, 0x1a342dead464a68ce26, 0x185b69a4c751988a228,
   0x1a244e17006e26d1461, 0x19b401b8bf512791461, 0x188bd18ea3451e0c251, 0x19f499a8bf351646018]

def area4 : Nat := 0x42000000002b780000090a50006020820080018df484a0000000000205205c0848000021204220120d9280b

theorem checked4 : Covered area4 :=
  Masks.Cover.packed hubs4 (by decide +kernel)

def hubs5 : List Nat :=
  [0x1a6c95ead43d1446028, 0x19b401b8a241990c237, 0x1a33f5d267268d4601b, 0x1a343192c74d228d445,
   0x195c95b6c450a28d426, 0x1a751a16de6399cc210, 0x1a742da8ce51264be09, 0x1a6c01f0db61a0cd41d]

def area5 : Nat := 0x104200020041540000801001204100d000000000000000000374000080380280000d80210002200c0080144

theorem checked5 : Covered area5 :=
  Masks.Cover.packed hubs5 (by decide +kernel)

def hubs6 : List Nat :=
  [0x19b435b4cb5d9b09a30, 0x1a34a1b8a0431746c2e, 0x19b42db8b15219cc227, 0x1a23f5acbc5a19c6010,
   0x1a6c51f2db619a82608, 0x1a342da8c7339486009, 0x1a6c2da8a250274ce30, 0x3398bc01b8c359998ca16]

def area6 : Nat := 0x10440001c210000020459401a000001008411000000000000000000000000000000000000002400000000000

theorem checked6 : Covered area6 :=
  Masks.Cover.packed hubs6 (by decide +kernel)

def hubs7 : List Nat :=
  [0x331823b140923d1403210, 0x34d9a445fcdb519a8c258]

def area7 : Nat := 0x820000000000000000000000210000000005000000840000000

theorem checked7 : Covered area7 :=
  Masks.Cover.packed hubs7 (by decide +kernel)

def exteriorArea : Nat := (((area0 ||| area1) ||| (area2 ||| area3)) ||| ((area4 ||| area5) ||| (area6 ||| area7)))

theorem complete : Covered exteriorArea :=
  (((checked0.join checked1).join (checked2.join checked3)).join ((checked4.join checked5).join (checked6.join checked7)))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,3,4⟩ ⟨4,4,3⟩ true 0 &&& exteriorArea = Palette.area ⟨0,3,4⟩ ⟨4,4,3⟩ true 0 := by decide +kernel

end Seven.GateStar.Joint.F2490

namespace Seven.GateStar.Bank

theorem r034443452 : AllLabels ⟨0,3,4⟩ ⟨4,4,3⟩ ⟨4,5,2⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs034N.fits Hubs443F.fits Hubs452F.fits Hubs034N.sound Hubs443F.sound Hubs452F.sound true 0 Joint.F2490.selected Joint.F2490.complete

end Seven.GateStar.Bank
