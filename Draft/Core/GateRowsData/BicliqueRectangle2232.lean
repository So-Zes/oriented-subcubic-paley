module

public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs023NSound
public import Draft.Core.GateRowsData.Hubs404FSound
public import Draft.Core.GateRowsData.Hubs435FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F2232

def table : Masks.Tables := Masks.Tables.stored Hubs023N.chart Hubs404F.chart Hubs435F.chart
abbrev Covered := Masks.Cover ⟨7,196,686⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x107a21543c, 0xd50e203, 0x1025547803, 0x11a38cea3c,
   0x11d38cea3c, 0xd4a38a9, 0xc715c70, 0xd55c0a9,
   0xd4a3638, 0xb8cea3e, 0x104822aae0, 0x1078815c70]

def area0 : Nat := 0xd01c4030008125000177faffc0034d9e9b3d0ace578c2d407501f6ff008a535b9fc63faffe4ff0c9ed3730bee7f9cbf6b70008011f7fc090db6f7ff025b7dbdbde096d26c69646581b7800e415e5fe5b5bbfc004affe75dc4d6db7a05ca55dcfe5b50002415f7fe495fbff4a5025b7dfd2d6cb7f2f409656da5b5000b2ffd38c020fbff7ff025b4e7db9e8b6f2fe6be02d82b7c27c001d30c001d2674a52fff4c3d2949b7d26cac70e6d085

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x1048423638, 0x12a3c23870, 0x131b8a3638, 0x1059063206,
   0x11fc107805, 0x1189e2a438, 0x10426ea803, 0x118cc5c406,
   0x1042095405, 0x134ac4e203, 0x131472a438, 0x11c1b5c406]

def area1 : Nat := 0xdbff0dd1dd767341468ed800315159c74719337dedddff6ffd9ff4dfb98d6734b4682d51436dbd9876d1d037d6df9ef6ffd9fc400bddf6730040000d5da511d9ce432500e50cfdff677dbff05d9fdf6ff00628299413551dbd7459d027d6ddfff6ff4001441b08d4734104000d553441c0854514006504f1dd04300080000002422000000090c8000d08e432500800000080000000000000000000000000000000000000000000000000000

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x121a1aa803, 0x10824ea51b, 0xab8e205, 0x106b6e38a9,
   0xd55c403, 0x1043d6aaa9, 0x1012a87803, 0x134a29543c,
   0x134ba9543c, 0x11db8cea3c, 0x11aaddc670, 0x118addc438]

def area2 : Nat := 0xfa6eed52198000536defedb6f8e3f18bedffbeeed7fd7ee93ba4efd7218a9b2a728fbc8b6e9eb24aa9b2bef8ff5ad2ef97fffded53198000fbfdefe1043ce7718ac9efbfded73559fd7800a98700029b2a72812c8b6e9cb04a29b284381258c2e987c24e98700029b2f76d5eed0479cbd5a3dff577e5a7c446987fa6efd7edfebf2a7eafbcc94e9fae4ffbf3fefcff4ed6efb7d77c0410010000536d4c6db6d0c351034ded36c087dd7c1c3

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0x1022b47803, 0x118c647c03, 0x11bc8cea38, 0x1080e2a403,
   0x10099dc403, 0x11b93ce206, 0x118ac4e203, 0x100a19c406,
   0x100b6c7805, 0x1043c23870, 0x1371b5c405, 0x10097ce203]

def area3 : Nat := 0xb7bf8eb6399dff8b685b40003a6a57941b90026dfd739a8efb39fbbf25a0df900605b400021ba15861ba4007db5358aaff979f39e2da24738b690461d767d2918e4bb500d34e3d8c2f510ad95c6fba53300415f61d75d50948e533502dffe7f9c0383f9e08a2001dff8b685b4000224a57943f80800db479988cfa0b7afb63998fe000000000038ea429209b0026869639aaff0000000000000000000000000000000000000000000000000

theorem checked3 : Covered area3 :=
  Masks.Cover.packed hubs3 (by decide +kernel)

def hubs4 : List Nat :=
  [0x10126aa403, 0x1061e2a438, 0x11e13ce206, 0x104161c0a9,
   0x1009f95205, 0x107c8dc671, 0x104936aaa9, 0x1054f4ea3c,
   0x110c41c671, 0x104d4a363c, 0x104addc43e, 0x10cab8ea3c]

def area4 : Nat := 0xfb3dec7d314821f9fca2800036c7a0c7e7f5a3ced5c318c4fa139555f3dc195b0bf10d000345d90d689fe435145f3d89571004655b6dc1958260000000265d86d2093922465136d85950a6515547d21b5826332d000105186d60b3c67736d475c195c03ccd7b6dc194fbfc00000024df96d3effe23c085b6d8997a1180009104000000000000000008004008000000081008465a6cec716d29b5f3fea2900026d7b6d7cfffa7eefd465cd9f

theorem checked4 : Covered area4 :=
  Masks.Cover.packed hubs4 (by decide +kernel)

def hubs5 : List Nat :=
  [0x125b8d5c70, 0x11bc71c406, 0x108b0dc675, 0x10906e363c,
   0x104a4a32e2, 0x106434ea3e, 0x107926a871, 0x118aa5c03e,
   0x10132ea403, 0x11ac66a438, 0x1078fe3803, 0x10787d5c75]

def area5 : Nat := 0xeefca036fbb3bfdb6c8b3600be5b4fff7fafaeebbb6ebbb9f601db3f082800059479b361084012f9d250749dbff6108937ce7c0004fb33bf8b4800000022524fb22b28a6e2304e3b39f882113409223bec16f021414304a4fb253ac067128196a3be602113400001ae5967021614944946b5778506512871681be003c00500001ae412400021090486fb05380430b6d002808b6efebbbefb9fff0b419bf0002af37fd9ade2aefbbfeeb9bbf

theorem checked5 : Covered area5 :=
  Masks.Cover.packed hubs5 (by decide +kernel)

def hubs6 : List Nat :=
  [0x1011c2a803, 0x11b9ceaae0, 0x11a4647803, 0x11b39a3638,
   0x133a82aa03, 0x11a0f55c70, 0x10c54238ae, 0x104aedc63e,
   0x11b944e203, 0x102181c403, 0x163a807803, 0x11a2c4e203]

def area6 : Nat := 0xaceda692180002046400021000602082979aca5a692758aab0da3bff2da00400960b6c0000b782da0b782db336d0da1bf52da8ad72da00000960b6c2100b782da0b782db12452da8ad4ada1b7c09802628b6800004803780d822daada1b6d0da0bfe8da0ad72da02638b68b6c0820b782da2bfaadb124d0da0af7acb3bed01a20d2422112d04813e804a2090ecb7b6c0583baf04640010020000446510d0001008042097944248010650201

theorem checked6 : Covered area6 :=
  Masks.Cover.packed hubs6 (by decide +kernel)

def hubs7 : List Nat :=
  [0x103554e203, 0x11a4e5c403, 0x109221543c, 0x102b6eaa03,
   0x11bc555205, 0x100d50e205, 0x1022a87806, 0x109b0dc675,
   0x118addc43e, 0x11a161c0a9, 0x109c71c671]

def area7 : Nat := 0xcefd94b008a920ffee021d0ef96b84afffbd4ee5adce2f9cf0008bbdb18ad2325a0b6c000096835809a62db8924948afb706919f5218292275e0b6c00019682581d702db012404839f78a689792182922a72aa290002969a4a69b2acae12886aa9bbca6c987008a922edec964d0ec96a258bf7bf5fc5a5ccae9878a68bfdb18ad23afeab6d802a969b5aebfabdfe1ac9eaafbfce7d101020202000028210002101a6868b6826e820824b18d

theorem checked7 : Covered area7 :=
  Masks.Cover.packed hubs7 (by decide +kernel)

theorem complete : Covered (mask 1372) := by
  have covers : (((area0 ||| area1) ||| (area2 ||| area3)) ||| ((area4 ||| area5) ||| (area6 ||| area7))) = mask 1372 := by decide +kernel
  exact covers ▸ (((checked0.join checked1).join (checked2.join checked3)).join ((checked4.join checked5).join (checked6.join checked7)))

end Seven.GateStar.Joint.F2232

namespace Seven.GateStar.Bank

theorem r023404435 : AllLabels ⟨0,2,3⟩ ⟨4,0,4⟩ ⟨4,3,5⟩ :=
  Masks.labels Hubs023N.fits Hubs404F.fits Hubs435F.fits Hubs023N.sound Hubs404F.sound Hubs435F.sound Joint.F2232.complete.read

end Seven.GateStar.Bank
