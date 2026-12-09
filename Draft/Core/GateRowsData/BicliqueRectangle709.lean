module

public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs002NSound
public import Draft.Core.GateRowsData.Hubs113FSound
public import Draft.Core.GateRowsData.Hubs143FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F709

def table : Masks.Tables := Masks.Tables.stored Hubs002N.chart Hubs113F.chart Hubs143F.chart
abbrev Covered := Masks.Cover ⟨7,196,196⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x121a186ea3, 0xb1d6261, 0x9c5e818, 0x93de818,
   0xa8cbe18, 0xa992431, 0xacde018, 0x965e018,
   0xa79ea51, 0xbb0ea31, 0xa88a218, 0x9e14631]

def area0 : Nat := 0xbaeffffffdd5b4f9ce7e87fdff735fd1db78007fffb08f29ef0bfff3ffcffaeb08cda2ffaff73fef8983b08ffebf08f00cbacf311fddc5b0f9cc660dcc7f735dd0530b08e711d00e292db6b6deff695b4dd62bc84693fdaff695b4c42308c0003fde922ffefffad4a4f4ae5a8c31ffebb7a9886f4af6cfd00f08ebaefebff49d4b4baee48a7a5eebb96d90948007e9fb08f29ef1ff751fecffaeb0ccf62fcaff33fff8101b08ef2bd00fdde

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x9a68818, 0x8f28818, 0xa88f028, 0x925c662,
   0xa8cc451, 0xa29e818, 0x9856218, 0x941b628,
   0xb2892a3, 0xa8cbe8a, 0x8f0f428, 0x8e92628]

def area1 : Nat := 0xffffce7ffbdff7ffddffdffddec67fffff7ffdecb759458c6baafc61ffbdde6b98cf68ff9ee637fbbde7b086f23ed958c2ffddcf6ffdd7f5ffdd7f5ffdded65fd7ff7ff9cdb6fdd45b4ff6ded3c525651ff4d7595f65ad3dd67fdb00000005945611f94d8c3c515651ff4d651df57dc75947fd3f94c000fd5c000b497c65ef955f5eb95671d6d58c45fd7df5f9c6cb50000000ffffe53f7fd5f5ffdd779fcbfff7dff7d3bff5ef23f41d7b1

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0xaacea31, 0x8fe4c18, 0x8fdea30, 0xb2dea51,
   0x9b4b030, 0xa84ce51, 0x8fcd430, 0x9f94631,
   0x9bcbe18, 0x9420a62, 0xbc0e451, 0xa4de018]

def area2 : Nat := 0xbfa9ffbbff9df47debff837c9ffabef9df0eba8ef816d3fff9aebfbffef7fbdaaebfbdfeffbbffef7b2dbaea6b216d16019aebbdafff9ffcfb6bffa3ecbfdbfff9ff8cb6aeba16d32da8a2b70dffbf1adf9a3b6de6bff6dffbf92da8a8000000168bafeaffaffe8ffcffeabba3fc3f79bee9ff88a6aada0002ffebfabfffffffdfdfdebfbdf7ffffffeffdfdbaa8ef816d3fff10805b40e5010400005b40410394065010430800000000000

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0xa851451, 0xa4cf028, 0x965b86a, 0xa65e818,
   0xa64f428, 0x9b4b230, 0x988b030, 0x8e83e62,
   0xa182631, 0x98de818, 0x941b862, 0x9968818]

def area3 : Nat := 0xbe5bbdf6fd9cd7ff7d6d2f75bbff7bdbdd6fb48000ff5a803baeb906ffb9ce6b3bbffeef3bfeef7bb8cefbfb104ff98000b6db9c77fb9cf7fb9ded4ff7bfef7bdbdd6fb98000ffda803802310dc435001802330d480710dcc3520180200000000000bffbfdfee79cf6fffbfdeb77bffeff7bddefbe800096d9641baeb90fffbdef7bbfbfffff3ffefffffedffbfb104ff9800090a310dd4b567198eb77dfc1f52fddf7e5380231041490000

theorem checked3 : Covered area3 :=
  Masks.Cover.packed hubs3 (by decide +kernel)

def hubs4 : List Nat :=
  [0xa4ca218, 0x9a2ac18, 0xa98be18, 0xb10f028,
   0x9d56218, 0x8e54428, 0x9e01051, 0xb503651,
   0xa54206a, 0x9f9a828, 0x9a60828, 0x8e16218]

def area4 : Nat := 0xf6dfff7fffcffcbdad7f5ffdfff33ff2db71693ff7ffcc000ffdfbe7ffb5feebd8cfe4bfdaf617fbadb69f9afe79ac8000ffffce7ffbdffcfffd771ffffce77ff6db37f73ff1fffc0007ff5be66b29ffcfff97715ff1be67de45b47ff14917f700005fd5be66d806d4fffd7f57f75be65fd3fdf5fd55b57f74000ffaffd7ffc9ee6adacff4ca7fbf37fde897adab7b7bfe8000b08f797bfc84a0b08c5b4ffcfeb316c2db3800b693ffcc000

theorem checked4 : Covered area4 :=
  Masks.Cover.packed hubs4 (by decide +kernel)

def hubs5 : List Nat :=
  [0xa54d430, 0xa4a0828, 0x8f16218, 0x960d430,
   0x8fd266a, 0x9893628, 0x9e14651, 0x8c62a30,
   0xa545e6a, 0x8e9a828, 0xb4cf028, 0x8d54428]

def area5 : Nat := 0xffe7ee7ef95ff7fffd771dfefae75fd7fff7d67ff3dd67fe3ffc7fededb7fffeba4f6897d7bed7fb3dfd0a62f610653ff3c6e48c027a3ffc6f203601ef18c03de0df42d2029006509f0dffffcf6fb3fffff6ffff5fffbcf7de7dffff6f7fe5fd7fe35fc79cf45a3ffdff6df795fdf9cf7de7dff5f656d25d449f0c42400023006502d202400a608c019400002d202900000000b8c6ca3ed947b4baec5219ce68a316927bb1846f610860000

theorem checked5 : Covered area5 :=
  Masks.Cover.packed hubs5 (by decide +kernel)

def hubs6 : List Nat :=
  [0x98a0030, 0x9c13628, 0x84db86a, 0x8e1b628,
   0xac5a828]

def area6 : Nat := 0xffbfad26b1b651ff74651beebad65947fd9bf54e03ffec0008a61004c4310048023fbc826310c000300c8a600008260000ffbea926b1b651ff54651beeaa965944000bf54e03ffec000ff3d8426319651ff74651be698c65947fd9b654e03ff2c0008a61004c4310048023fbc826310c000300c8a6000082600008a61004c4310048023fbc826310c000300c8a6000082600000000000000000000000000000000000000000000000000000

theorem checked6 : Covered area6 :=
  Masks.Cover.packed hubs6 (by decide +kernel)

theorem complete : Covered (mask 1372) := by
  have covers : ((area0 ||| (area1 ||| area2)) ||| ((area3 ||| area4) ||| (area5 ||| area6))) = mask 1372 := by decide +kernel
  exact covers ▸ ((checked0.join (checked1.join checked2)).join ((checked3.join checked4).join (checked5.join checked6)))

end Seven.GateStar.Joint.F709

namespace Seven.GateStar.Bank

theorem r002113143 : AllLabels ⟨0,0,2⟩ ⟨1,1,3⟩ ⟨1,4,3⟩ :=
  Masks.labels Hubs002N.fits Hubs113F.fits Hubs143F.fits Hubs002N.sound Hubs113F.sound Hubs143F.sound Joint.F709.complete.read

end Seven.GateStar.Bank
