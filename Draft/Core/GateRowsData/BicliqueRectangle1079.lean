module

public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs005NSound
public import Draft.Core.GateRowsData.Hubs131FSound
public import Draft.Core.GateRowsData.Hubs210FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F1079

def table : Masks.Tables := Masks.Tables.stored Hubs005N.chart Hubs131F.chart Hubs210F.chart
abbrev Covered := Masks.Cover ⟨7,196,686⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0xb90e439, 0xd5a3a39, 0xc755672, 0xd59c8ab,
   0x1558e44001, 0x1ab1c81002, 0x18eb902004, 0x14e1446a28,
   0x1893507430, 0x1a5bf54602, 0x19b31c5027, 0x16a2ac7201]

def area0 : Nat := 0xfffffdfffafeffffeffed2ff9ffbffbdffffffffefffeff7ff6ff7dfbfafef77fe7bed2ff9ffbbfbd7f5eff79cfbaeff7ffffff5dffafff7ffeffed0ff9f79fffdff7ffff7dfffeff7ffeff7dfffaffff7fe7bedaff9ffbbffdffdeff7bffbfeff7ffcff7dfffaffff7de7beda7f9ffbbffd7f5edb7bdfb28ff7ff6ff7dfbfafffb7fe7b6d2fe9ffbbfedff9eff7bffbfeff7ffdfff5dfdafffb7de7f6d8369f79ffede53edb77dfb08ff7f

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x1940ec7218, 0x1a31c86002, 0x16a2183004, 0x18e9440401,
   0x1868e40c03, 0x1a710c6e18, 0x19c2186a18, 0x1619c85002,
   0x1518c85009, 0x19c1447218, 0x166b0c6a28, 0x1a728ca233]

def area1 : Nat := 0xef2fb496d88ff4f9ecff8fffda407fdefffbeaeff9882a9caebaf061ed94770f9e4ff8bff50407dd6ff9baaeff188280008428b4821006418b69729fffca4058066da8422f698008000ebaf0c16d80771fbedff9bfedbe07dc67faaaaaff1efa80008e29b4921004400920f287ff0a4020806588e2ad698828000afaebc96d88de4b98c528fb1cbe0679acc7b4aed696f829caa4a6be9ed945e4b9845b8ffd4be00692df5b4a6df96f80000

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x1391446002, 0x1869a8601a, 0xd39c894, 0x1789a85001,
   0x14d9c86001, 0x1a318c3008, 0x174b0ca209, 0x16a1683010,
   0x18a9f06011, 0x1722707628, 0x17d270e430, 0x1a3434d433]

def area2 : Nat := 0xbaadb6367b1e312fe8fec6fd91493da57b39aa90c63fd0800069bbe52481c33ad9cda73fdb9051081f6336980002fd83e0969fbea6180493ad363ea57d9a481b2c24036932ca04103e090afbf3efe96318be87ecefcb3db1da77bb10832d2ade00008a2b10504216118820b28165b10d2ca369b8a280008670000b00a29aabd88822d2238aab5a29a2f28000000229e33108009a2d84345216118b68b684b491493da769b8a290c28860000

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0x1a73900601, 0x13e1445a03, 0x1a71a89412, 0x156a6c6428,
   0x1722707a28, 0x186b506429, 0x1869fc7430, 0x2a32e0ec0602,
   0xca21a39, 0xcda2a9b, 0xd19faa3, 0x18aa8c1401]

def area3 : Nat := 0xd4256416182ca72900fcf6fb98c23b1cbee0001b6c6da7fe9cda77517dc7d210904bf8efe57510481f790482bf86da3fe91487240fbc461129002404b43af2190400004832d00000000d435e456192e717b543486fb18c65904ffc0001bec2da3fe906135157dc59e76b10dbfefdd7512799bf72792bf441041000211415394096063109286f9065025819f42310b644104000d4256414102c21a90064043018c2190600000014404003fe9

theorem checked3 : Covered area3 :=
  Masks.Cover.packed hubs3 (by decide +kernel)

def hubs4 : List Nat :=
  [0x14d9285001, 0x17226c5001, 0x1a31a85a01, 0x1641a86001,
   0x19b4347201, 0x1a728ca201, 0x19b2343002, 0x1869c89c02,
   0x17eb903004, 0x18e9a84404, 0x18aba46004, 0x16a30cd404]

def area4 : Nat := 0xed258c42d80ce029801082101be42301840000194c218000004919ec2da0f29ada0b682791bec2ca0b610db1844279000004903a82d82f390da0f7806c02882ca0b700d90410048000080058c42d804202da01002311be4100000000018c4e194000eff577d2da0fe98da0b68a7d1b6d2fa1b710ff01080690000eda5acc2d82fe929a0b282301bec2fa1840000194c2180000ccb5d5c3dc25636d32b2a02598441481ad50c2228ed6dc000

theorem checked4 : Covered area4 :=
  Masks.Cover.packed hubs4 (by decide +kernel)

def hubs5 : List Nat :=
  [0x1a73913604, 0x19b4543005, 0x19b168300a, 0x17eb183010,
   0x18a9a83011, 0x1a71a8a212, 0x1a78e46e18, 0x1723006428,
   0x153a7c9428, 0x1809c87630, 0x1879c87830, 0x17fba4ce30]

def area5 : Nat := 0xc85da174c757b1ee78b182fc3b9f4e41e978a6db710800000b8c7e752a11731bdc43602fd3ef51907eb1b8c1be40800000a00504422104000d0024023110c4190400000018c40000000884731528817b3aacab963fc339112c16b1a8cfbf50800000921b00565308402f28908021110821018c4b33800440100009297d252980c60b1841bc1292c2133c3ce5b397195000000098c7e616309631b8c43200a5bc210003eb1b8c56416308000

theorem checked5 : Covered area5 :=
  Masks.Cover.packed hubs5 (by decide +kernel)

def hubs6 : List Nat :=
  [0x1a728ca247]

def area6 : Nat := 0xd62500121010800900108000000063010000000108000318900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

theorem checked6 : Covered area6 :=
  Masks.Cover.packed hubs6 (by decide +kernel)

theorem complete : Covered (mask 1372) := by
  have covers : ((area0 ||| (area1 ||| area2)) ||| ((area3 ||| area4) ||| (area5 ||| area6))) = mask 1372 := by decide +kernel
  exact covers ▸ ((checked0.join (checked1.join checked2)).join ((checked3.join checked4).join (checked5.join checked6)))

end Seven.GateStar.Joint.F1079

namespace Seven.GateStar.Bank

theorem r005131210 : AllLabels ⟨0,0,5⟩ ⟨1,3,1⟩ ⟨2,1,0⟩ :=
  Masks.labels Hubs005N.fits Hubs131F.fits Hubs210F.fits Hubs005N.sound Hubs131F.sound Hubs210F.sound Joint.F1079.complete.read

end Seven.GateStar.Bank
