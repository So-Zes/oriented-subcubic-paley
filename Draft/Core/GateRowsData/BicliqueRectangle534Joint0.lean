module

public import Draft.Core.GateRowsData.BicliqueRectangle534Chart

@[expose] public section

/-! # Independent joint-mask checks on common hub triples -/

namespace Seven.GateStar.Joint.F534

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x9d8dc1a1d9c626c1, 0x990cb029aa1dba60, 0x810ec65733563860, 0x8087636399baa4df, 0x805caca1e94d5288, 0x9443113021ba94df, 0x8ec51350114d8288, 0x8c8609e00b561860]

def area0 : Nat := 0x73e642a00032080000000210e27660f9070157b8df10ec081

theorem checked0 : Covered area0 :=
  Masks.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x416ff509ae9016, 0x46a852746dae2c, 0x4c6d935ab8a027, 0x58c5b6b554de16, 0x8e9aeaa38d51cc34, 0x6a4717e3954827, 0x638e2508ee9016, 0x5523ca11da022c]

def area1 : Nat := 0x9ce3a4a02c9d64035008e405d8f616f9c798b7b26f95bc0e90000000000000000000000000000000000000000000000000

theorem checked1 : Covered area1 :=
  Masks.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x6a14734269c627, 0x4eaae633f14827, 0x5c7551aa869016, 0x630ff64cd07c16, 0x550a71a444ea2c, 0x47d1b31d0a022c, 0x804e2178119632a6, 0x8448803504d5ba60]

def area2 : Nat := 0x80150115cf4403e59ee5b0001251308c0108434004000b40180040000000000403200d0000000000104c0002005a00e001

theorem checked2 : Covered area2 :=
  Masks.packed hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0x8061c241ed4d0edf, 0x8a078069cc4cb888, 0x806962e732b4b888, 0x8097c1739c79ba60, 0x8ca2c716cc727434, 0x47a85715515c34, 0x473016cc727434, 0x8d8ca71733563860]

def area3 : Nat := 0x244000002000000002d5824880840000000b442888020041c2151008813000000015d02502088815043020514cc000

theorem checked3 : Covered area3 :=
  Masks.packed hubs3 (by decide +kernel)

def hubs4 : List Nat :=
  [0x4dd51899cdba60, 0x8c994e21e94d5288, 0x6269e8b3297c88, 0x82190aa7d94048a6, 0x8882f351ed51be88, 0x9006d0c29d540288, 0x57d139d1961c60, 0x844489e732a91060]

def area4 : Nat := 0x8008084418c1b08030434dff021000c34fe00016d4c75c000

theorem checked4 : Covered area4 :=
  Masks.packed hubs4 (by decide +kernel)

end Seven.GateStar.Joint.F534
