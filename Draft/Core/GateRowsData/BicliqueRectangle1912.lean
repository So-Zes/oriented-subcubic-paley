module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs013NSound
public import Draft.Core.GateRowsData.Hubs111FSound
public import Draft.Core.GateRowsData.Hubs501FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F1912

def table : Masks.Tables := Masks.Tables.stored Hubs013N.chart Hubs501F.chart Hubs111F.chart
abbrev Covered := Masks.Cover ⟨2,686,2744⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x2f371244e03e, 0x1a72489220, 0x19b3b18608, 0x2b3518e06027,
   0x346971c05016, 0x171aa4ea3e, 0x354a94387c28, 0x19f4957671,
   0x17630c9210, 0x32e79b8c6017, 0x34e62248ce3c, 0x3368caa4781e]

def area0 : Nat := 0xe60fb9bda6dd01de6de934a6f79f7e7ff9ffe3ff9ff43de97a4aec83fe2ffefbfaed2bbfae70b3a0f30bba2f70df41c887fe67fbbfeeee59fde73b97fee398e4269884425309d467989e63989bee7ff8ebe7d39e7679ca2faee29b768e2bb54ec3aabeffdaf76ffd2d9df7ff57f36faeb6fbbaf3ffefeefdbcfeebc2f18f506559f1c67f9fec06d2bceaf72bf58ef6bdeedbeba63579dad34d9cb67579dee3718d524f31d320af9f7e7159d

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x2d454a48ce20, 0x2b33d1647630, 0x31c719d8e03e, 0x2f4599e8e018,
   0x3528e4615c38, 0x2e36da18ea38, 0x3268cb7c6020, 0x18e2b8e003,
   0x2e269b0d5259, 0x33692b810c7a, 0x2fd59aa4ea1b, 0x1a938cea3e]

def area1 : Nat := 0x802b082a62bc8f800b7190e2a719d465d595567503f764d98308a08230888222008082228a53b8a6b5a776de7bfd43e7aab6a8b8a44989aa24a8baa0a28f28d28edae4eb3ca756b21889659692765c483824bed3de5ad9fde7fb8fb25fc0f7e7ee9794cf59fff7dd7ff61dddb984cf230618c22b20ef872218ca3d64f292d6cc413924f50396c8982f66f30b222a31a0248e9296cb7bffe7fe3794b9db696cb596de6ff9fba4f9baffcf796

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x319618e05013, 0x31b6a2b95263, 0x186bb12408, 0x35294b5d8808,
   0x33e9b1c4d259, 0x31c4a9c0dc18, 0x3548e389360f, 0x2f45da6c9a3c,
   0x33671a347c35, 0x186a6d2420, 0x1a946ce238, 0x18e3895c70]

def area2 : Nat := 0xde5ff2ff8efdf7fcffd379e7e611cc054105246e315f42391fec793ffdb4df6baa39e3bed4fd4af47795ba47715ffd6bf55940b683740cf01bc1ff8efe3ff75ffede7febffedfdffbff824c5b2240e493a8cd65062c798eee3aa0ab22a30e2412308e3111c46913ddc8c219c4ed215b0d6f3b6c374230865805b4d940590490041012405304d81c946fb0ad86390aa82da1bf8a18828a210000a25a0b682da30d67a79a4eb76af3a7950a00

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0x1aa3d5546f, 0x18e388ea16, 0x3052b8f85c28, 0x2b33e9d44818]

def area3 : Nat := 0x800200180002808020c010420000000000000000000000000042300804208002082008b08a0405005001490024010041080000000000000000000000000b6808209604001d280023faad20b00010034021002402520a403cc07f077a17e0ff01f7099007005f415a00c015804b006401cc063017007e03d014c019107603c80d641f90e40314240000802002000000108042009507009f515e01c425a008424000000000000000000000000

theorem checked3 : Covered area3 :=
  Masks.Cover.packed hubs3 (by decide +kernel)

def exteriorArea : Nat := ((area0 ||| area1) ||| (area2 ||| area3))

theorem complete : Covered exteriorArea :=
  ((checked0.join checked1).join (checked2.join checked3))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,1,3⟩ ⟨5,0,1⟩ true 2 &&& exteriorArea = Palette.area ⟨0,1,3⟩ ⟨5,0,1⟩ true 2 := by decide +kernel

end Seven.GateStar.Joint.F1912

namespace Seven.GateStar.Bank

theorem r013501111 : AllLabels ⟨0,1,3⟩ ⟨5,0,1⟩ ⟨1,1,1⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs013N.fits Hubs501F.fits Hubs111F.fits Hubs013N.sound Hubs501F.sound Hubs111F.sound true 2 Joint.F1912.selected Joint.F1912.complete

end Seven.GateStar.Bank
