module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs001NSound
public import Draft.Core.GateRowsData.Hubs054FSound
public import Draft.Core.GateRowsData.Hubs141FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F205

def table : Masks.Tables := Masks.Tables.stored Hubs001N.chart Hubs054F.chart Hubs141F.chart
abbrev Covered := Masks.Cover ⟨2,686,2744⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x61aae4aa28f861, 0x301641c48a00, 0x62aee7128c5021, 0x34e8d3213a64,
   0x355a4458c818, 0x2d6451dcc223, 0x68ca33b14c5013, 0x6a540903f5a861,
   0x347721ac7a18, 0x34880bc86401, 0x33a572906428, 0x3398738cc818]

def area0 : Nat := 0x10061be1ed0789169e493924c0c0008469f0a484073b4c40331c0d2000408cd101c4031dfe55d1080598101e50f976c42b23129bf06d430c0690c03924efff34c86591e6ad0f942c65995b65be14f653b94be50b116401117d27fd06325ff060a1dc034a11db7fc5be365cfd7926c8d226c089637fe5ff042adff17fc0d2034010e87fc5fa85349f6a7dc9972cb8087363cccf3ffcd36af7cbae365c142273c5ff016084037f04d321084d1

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x3557fb588230, 0x3166ea00dc39, 0x3006e3651432, 0x3166a3394830,
   0x6a92f8aa30c430, 0x2dd4a9b86008, 0x3016a300e629, 0x31677208c811,
   0x348733392a15, 0x3568b3213601, 0x34f6421cb805, 0x35280b587a24]

def area1 : Nat := 0xada696385fa96a843200a80095f096ce5ba9fb91acdffe1af00924a7824c1ce96bc006063c0e6d7fe5ba96a84a65fff16a75b7967dfeedea44be5ff804811400001000000000000012007c04b402481ec96b44c2842004092e842000004a4800a403159442084669ff061200a000056916e85bd25ac1e6142c47905b052a0664128271814f14a446192f842191a8420930e4ef010042010400000210000010096c96e85b827fc5a4866e10b

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x35480b18d228, 0x30f5e0c82201, 0x35395459d2c0, 0x3466c9ac701b,
   0x2fd67319482a, 0x339871907606, 0x3156e228c62a, 0x31c521384e02,
   0x6451c5c28d1451, 0x3466a274601a, 0x2f64394c4018, 0x348732a4d62e]

def area2 : Nat := 0x114b310c0194042152555d70ce8021011c43610fc00f109212043814f3d7fd4f610b90a70c610e343d90aadb7c003429c38f523104604182db6f3d9ec001826f0998026084800a003431946b426014406714e35491afa04c00924e6c12c2f7820307e81aa04e012804301b804248c00000000002082922080088268086867e0da02421aa820c09c00e60bac67c1b481200218fe90ca8a493db041029a8fee1fa07ea08b07d810805a21e3

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0x2e25220c6400, 0x35687b51525c, 0x3368ea747832, 0x355632749223,
   0x3368ab70b232, 0x69701642346002, 0x1a43e93a72, 0x34d6ea1cc21a,
   0x3556eab10e50, 0x34b501d46428, 0x34f8b3386411, 0x3156629cc832]

def area3 : Nat := 0xc7ce1b382ff10886de09782f68418002491233a487820a093a30e020804010e06b408284359f600820914032ca7e35f4c7000200000001080020000042205d800e0df002200102480910000000000000000000000000d6226c48bc2d20db7200ccb4210001002088ce0210004210484232fcc3036fccf7212cdf527d88a73ae0e6d339cce633905b496c85b4041010c00005f501425b317d01cc263200137d453002205b423100840008800

theorem checked3 : Covered area3 :=
  Masks.Cover.packed hubs3 (by decide +kernel)

def hubs4 : List Nat :=
  [0x2dc511acc220, 0x69101389305c08, 0x18eb58f22a, 0x1a43acd600,
   0x17d3910e5c, 0x34b6ea28e261, 0x34180b210001, 0x34b80b215220]

def area4 : Nat := 0x100104145014854bd45151440000001008422c000402000014d05340042001841601295ac000148041444310064101001000000210410401080012100441010800008420105900c4414111161402104d0410410462844012d009490ac4b4124c0000100060022804000002d210044400000411108449300404b90210422024208a00000c290044f492c84b48030414936e002118442012c0485110c4111184460118463019a04001944490

theorem checked4 : Covered area4 :=
  Masks.Cover.packed hubs4 (by decide +kernel)

def exteriorArea : Nat := ((area0 ||| area1) ||| (area2 ||| (area3 ||| area4)))

theorem complete : Covered exteriorArea :=
  ((checked0.join checked1).join (checked2.join (checked3.join checked4)))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,0,1⟩ ⟨0,5,4⟩ true 2 &&& exteriorArea = Palette.area ⟨0,0,1⟩ ⟨0,5,4⟩ true 2 := by decide +kernel

end Seven.GateStar.Joint.F205

namespace Seven.GateStar.Bank

theorem r001054141 : AllLabels ⟨0,0,1⟩ ⟨0,5,4⟩ ⟨1,4,1⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs001N.fits Hubs054F.fits Hubs141F.fits Hubs001N.sound Hubs054F.sound Hubs141F.sound true 2 Joint.F205.selected Joint.F205.complete

end Seven.GateStar.Bank
