module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs002NSound
public import Draft.Core.GateRowsData.Hubs141FSound
public import Draft.Core.GateRowsData.Hubs440FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F881

def table : Masks.Tables := Masks.Tables.stored Hubs002N.chart Hubs440F.chart Hubs141F.chart
abbrev Covered := Masks.Cover ⟨7,196,2744⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x3508d3d1ca74, 0x172a906629, 0x1a4198761a, 0x351a3ab0ec3a,
   0x3187f3607a04, 0x3539c4795a02, 0x2e55628cec32, 0x316561e4cc2b,
   0x3518d3d1ca74, 0x35080b99c474, 0x31a6e8f4782a, 0x33a642b45018]

def area0 : Nat := 0x95fe003000000014980000000002001852614b000014da04bfbef0ef4993fbf19357ffd7fd2edfffddbf7bffffe7ffb6fb000327f8871005000000000022580010000005221e8871065bfff37fadfbf3f3dff5ff47babfffefdd7fbfffbffbfff57fddff3ffedf95bd35fb73fd67fb7f55fddffddfe79fffff7ff

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x348478e80803, 0x33a642b47c3b, 0x1a421c6419, 0x3538d3952474,
   0x3388093c5609, 0x301769d00c01, 0x180b14ec2d, 0x350733307a04,
   0x3518d374ec63, 0x2e66cab10a3b, 0x31e76385583b, 0x2a54b9c87a2a]

def area1 : Nat := 0x10450cf0008000000000050440020240000000408b000374d9ca98750000969205f54d21c48331466f1d9cf977d10440000001c7f0001852000001261898560041852000043950f3b5ddc7feff597e96d205f35ff1cfe7b0e6eb5fcc7efbf92cc0000003c7f0b7385e8a7e27af1dfade0b638fe824ec3b4af1efd50994d5c0701aefeff67f87b069ddff3ffffbb96fd92cd45510cfcffcb7b9fefeff67ff7ffedfdff3dfef3dfeff

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x3516f1d0bc3a, 0x31d561704a09, 0x3538b0cc3209, 0x3388c28c9c19,
   0x301769bccc15, 0x350730e81004, 0x297398f47823, 0x31a72b19585c,
   0x3508e399383d, 0x33a9bc615a51, 0x19d4593a55, 0x31e4e9985612]

def area2 : Nat := 0xa4ac844ab34000ada4000045ca410b14939a6a4856b4beb5b0001465000167918640000001445108c61900090460089671000000000000000000000000000000000000000000000000024a54652b15679bff40000efdec51b9c739befd2de84bd771a02c84480240000000000000000000008202020844b0ae80ba02c844836e0088222a4c034205002228a82222a5cb1ae80b20588e2da6c2be0024c47635c8c7dabc08c31788e66b7cafe

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| (area1 ||| area2))

theorem complete : Covered exteriorArea :=
  (checked0.join (checked1.join checked2))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,0,2⟩ ⟨4,4,0⟩ false 2 &&& exteriorArea = Palette.area ⟨0,0,2⟩ ⟨4,4,0⟩ false 2 := by decide +kernel

end Seven.GateStar.Joint.F881

namespace Seven.GateStar.Bank

theorem r002440141 : AllLabels ⟨0,0,2⟩ ⟨4,4,0⟩ ⟨1,4,1⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs002N.fits Hubs440F.fits Hubs141F.fits Hubs002N.sound Hubs440F.sound Hubs141F.sound false 2 Joint.F881.selected Joint.F881.complete

end Seven.GateStar.Bank
