module

public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs002NSound
public import Draft.Core.GateRowsData.Hubs142FSound
public import Draft.Core.GateRowsData.Hubs340FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F862

def table : Masks.Tables := Masks.Tables.stored Hubs002N.chart Hubs340F.chart Hubs142F.chart
abbrev Covered := Masks.Cover ⟨7,14,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x477453326a2e2c, 0x4850262cd13e27, 0x508a619c466e16, 0x4e7282f3613e27,
   0x48cf94594a6e16, 0x405553a5087c16, 0x47a946f1b22e2c, 0x402ae1d285c627,
   0x4091b70bf0ea2c, 0x810a01255466aa68, 0x5929fa9a2c324f, 0x9b07a098cd515c34]

def area0 : Nat := 0x4408080354402090a28c8b10

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x818e66d56bf1b02c, 0x815ccd3a9a84a427, 0x80c7a4f8f508d816, 0x80caede00a2d4a4f,
   0x4a4fe6f0914e34, 0x804fa5e0137a866d, 0x4041a52c44bc68, 0x4342da3a2d8a9a,
   0x50b5562a7a2e2c, 0x402297f4d1bc34, 0x4b6ae3344e6e16, 0x5511b19cd53e27]

def area1 : Nat := 0x2803441280a1840630451207a

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x80c330972d493468, 0x8447aa18b8b5b26d, 0x81856b41dc7268c9, 0x495472f34c529a,
   0x402563b5562216, 0x8144b303b2a62234, 0x829b0fc9b8690a4f, 0x404ef1daba6827,
   0x4027b72c6d342c, 0x808a8fe7d8f66a27, 0x809194394b993c2c, 0x8048ca54c1ce2616]

def area2 : Nat := 0x30028000a0a40c0c00220000

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0x4755431bf1b02c, 0x4e2aa1ad08d816, 0x4791963284a427, 0x624de378914a4f,
   0x50a9e63284a427, 0x54a369a45cd816, 0x8c5b2ad1ad08d816, 0x80866a689d08d816,
   0x4946c63284a427, 0x8e016d7428914a4f, 0x5d25231bf1b02c, 0x83dcc6ca80914a4f]

def area3 : Nat := 0x2420c26140053030049080090

theorem checked3 : Covered area3 :=
  Masks.Cover.packed hubs3 (by decide +kernel)

def hubs4 : List Nat :=
  [0x5de70652728a27, 0x66ad97f8914a4f, 0x4eee01b4e1fc16, 0x44b127f5514e34,
   0x4d8a52f05e8e68, 0x4085d6bc447c16, 0x404da37cd1c627, 0x4028928268ea2c,
   0x40a84a8271a627, 0x40c4254448da2c, 0x406d08c4e09e16, 0x4e262284e1fc16]

def area4 : Nat := 0x309d510c00010900000001409

theorem checked4 : Covered area4 :=
  Masks.Cover.packed hubs4 (by decide +kernel)

def hubs5 : List Nat :=
  [0x62e2452b88bc68, 0x5f673635093e27, 0x530e61abf26e16, 0x82594b418bfa6e16]

def area5 : Nat := 0x20010003005900c104

theorem checked5 : Covered area5 :=
  Masks.Cover.packed hubs5 (by decide +kernel)

theorem complete : Covered (mask 98) := by
  have covers : ((area0 ||| (area1 ||| area2)) ||| (area3 ||| (area4 ||| area5))) = mask 98 := by decide +kernel
  exact covers ▸ ((checked0.join (checked1.join checked2)).join (checked3.join (checked4.join checked5)))

end Seven.GateStar.Joint.F862

namespace Seven.GateStar.Bank

theorem r002340142 : AllLabels ⟨0,0,2⟩ ⟨3,4,0⟩ ⟨1,4,2⟩ :=
  Masks.labels Hubs002N.fits Hubs340F.fits Hubs142F.fits Hubs002N.sound Hubs340F.sound Hubs142F.sound Joint.F862.complete.read

end Seven.GateStar.Bank
