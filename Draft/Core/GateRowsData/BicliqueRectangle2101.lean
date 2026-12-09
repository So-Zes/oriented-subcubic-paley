module

public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs015NSound
public import Draft.Core.GateRowsData.Hubs313FSound
public import Draft.Core.GateRowsData.Hubs534FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F2101

def table : Masks.Tables := Masks.Tables.stored Hubs015N.chart Hubs313F.chart Hubs534F.chart
abbrev Covered := Masks.Cover ⟨98,14,686⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0xd5a3aab, 0xd58e439, 0xb915639, 0xc75c872,
   0x1772ace423, 0xd59c800, 0xc747200, 0xd5a3a39,
   0x18eaacf612, 0xaace400, 0x18eb901809, 0x174aac7209]

def area0 : Nat := 0xffdfff7ffcffffff7fff5ffffffffeffff7fefffb9febbffffffffffff7ffffff7ffdfff7ffdfffbffcfff7ffdcfefffffffffffffefffffffffffffffffffffffff7ffffff7ffdfff7fffffffff3fffffee7ff5ffffff7ffdfffffffffe5ff5ea52fffffbbffffffdce4ffffce4ffbffeffffffffffbffffff97ff3ffffff77fcffffffcb2d33ffffffffffffffffffffffdfff7ffdfff7ffdfff7ffdfff7fffffffffffffffffffffffff

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0xd59c8ab, 0x18e8e42209, 0xd58e400, 0x1559c84412,
   0xaad240c, 0x1ab3903a0c, 0x18eb91240e, 0x18eb911a1d,
   0xc755672, 0x1558e45412, 0x1762ac7215, 0x1721c8641d]

def area1 : Nat := 0xefebbfa6fabfff6fbabb0ffffffaffe9beaffebfba0003fffffefffba087ffbc417f7da086c03fffdbee6fa8000feebffffefffbffebffaffebffa7fe9ffffffffffbffffffbffefffbfffffff7ffbfff6fbbbeafffeff8eefbfdfffff90fffefffdffdebf20000000ff9ffb7ad8bff3ff7fff3ff5ffd7ff7fff30003f2f6cb9b2c643ac03fcbffaffebffaffedffaffedf925ffdfff7ffdfff7ffdfff7fe9fffffffffffffffffffffffff

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x1ab4748c3d, 0x1741244001, 0x1ab1c83a0a, 0x1972b4e40b,
   0x1542487216, 0x1559c85422, 0x17a1dc722a, 0xaac7200,
   0x1721e80200, 0x1391640800, 0x174aac6200, 0x15610c7200]

def area2 : Nat := 0xffdbff64113ff60003ff6ffdbfff9457ff72da21051147ffffffffffffd3ff7ffd7ff5ffd0611084021008404011044610ffdfff71143ff6114080220096544953f775953f6751506102da0b680000b6800000002ca0000000000000000000000000bcbef270002f2fbc8e105bcacf39bc8cf29bc9ef371046f3b10c042100004109454020104041110065058414000945440110400001042f23bc8c0001040b282ca00202ca00000000020

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0x14a1d07200, 0x18aa987200, 0x1569c87c00, 0x1a89e0e400,
   0x18eb902a09, 0x17a2ecee0b, 0x1972a0e40d, 0x1721c87614,
   0x183aac7217, 0x1ab39d563c]

def area3 : Nat := 0xc96b2520001fc4c949248ff5b252c948000ade90400001b6898ca632000263200000000001fec3f10fe47fb367259a1fc4410334dc41714500031050000fe4c417525ffb7525c4144202da0b680000b6800000000000fc4a6c2ff43f129b00000000afe39b5f6d7db52da3f7dc4144101040410104000010400003f10fc43f10fc400004143f10000c417105c414000c4171050000fecff171050000b680002bf8afe00002da29b0a6c29b0

theorem checked3 : Covered area3 :=
  Masks.Cover.packed hubs3 (by decide +kernel)

theorem complete : Covered (mask 1372) := by
  have covers : ((area0 ||| area1) ||| (area2 ||| area3)) = mask 1372 := by decide +kernel
  exact covers ▸ ((checked0.join checked1).join (checked2.join checked3))

end Seven.GateStar.Joint.F2101

namespace Seven.GateStar.Bank

theorem r015313534 : AllLabels ⟨0,1,5⟩ ⟨3,1,3⟩ ⟨5,3,4⟩ :=
  Masks.labels Hubs015N.fits Hubs313F.fits Hubs534F.fits Hubs015N.sound Hubs313F.sound Hubs534F.sound Joint.F2101.complete.read

end Seven.GateStar.Bank
