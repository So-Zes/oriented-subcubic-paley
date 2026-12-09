module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs001NSound
public import Draft.Core.GateRowsData.Hubs123FSound
public import Draft.Core.GateRowsData.Hubs414FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F262

def table : Masks.Tables := Masks.Tables.stored Hubs001N.chart Hubs123F.chart Hubs414F.chart
abbrev Covered := Masks.Cover ⟨2,686,2744⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x1ab42190b2, 0x6a8e25728d0671, 0x355a3465c63e, 0x3544b1d4aa11,
   0x18b3c8f255, 0x6a8e2389940a02, 0x31b7eaa8ea3e, 0x3528d9d46c06,
   0x2e2389947806, 0x1ab3acd60e, 0x35471ab94675, 0x32c711542205]

def area0 : Nat := 0xff6f7e3d6cdc8b3e3e502be2cd1adf39d9b923f58dffefdcb066dd807f1559a346e507b7ad0fb836f5b3f64439c220e289072c4cbd76e5009746053a60c99d77bdf8b762c40f84347cb52ad5bb568d1af76333abe5affdadf8f5b3722cf8f940af8b346b7c6766e48fd633ffbf72c10a76017c55668d1b941edeb41ea0cad6cfd910e708838a241cb132b5da94025d1814e98326755ef4e0dd8b103e10d1f2d42a568d5a346bdd8cceaf96b

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x35299c661096, 0x18eb588e1c, 0x2f2712e4803e, 0x3528c9f8b03e,
   0x31b791c4c40e, 0x3527ead4ea49, 0x323591002606, 0x2f87132cea3c,
   0x3398da008a0d, 0x35471aa8ea61, 0x31c703715c05, 0x3245ba000c04]

def area1 : Nat := 0xfe607c405e6580b66e58c03eb49bbf7ff9ff430689beea488022968ad7ecc5d27347e3b7215ffd71d1bbf3b8ddb87b9dfe060c08042080091a24680006669d1b360f9914afca8f1adc01068e44216ac383a66c08d1269190528520961afca1e000000e22d8c420e52a9501dea522400b432f1e93144c015487fead3275c4d6ae5865c2c309023858b122508302ae5c8d7ac41b80000400102410302150070a4700341000010c0c903221489

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x30867a1c3e0d, 0x3328e38d4692, 0x6ab468cb8d86ae, 0x3528ab8d5c70,
   0x346833b1523e, 0x3528ca28e006, 0x333591d4a83c, 0x3558e381363e,
   0x2fa792009804, 0x3198ab8c7c2f, 0x3287c2891c28, 0x329711d4d43c]

def area2 : Nat := 0xff6a688d21000e5e3450320344807ab44ba9011107bc0ec521a6cf9fee06d18f7251afb52001a313004cf81000c1a040081000000132240a346ad129168817123c301003468d1a3400d14688083468404409c50b1abb6a90d915e8d2ae7c9902e04b0a027850603427151b70300a34010203583d00c183001f7c846225c10605580812a4009504008800000050000000000000d003060d1bb403061e0870a044899a1418113bc4c7c8af46b

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0x333752fcea20, 0x3558cb88f40d, 0x1722590e40, 0x179274f255,
   0x1a42591c07, 0x352a03c88003, 0x308679447c03, 0x355a33c8e047,
   0x35585add0006, 0x341792e03e13, 0x3205c9e4260d, 0x32179260ca40]

def area3 : Nat := 0x6a0c60442016001e3000000000036e1598002101047a0cc0000113805e9c4b304bc2237e8d50400100001a0028500042810c0d39566f00a84800608103108246011a3000000000000004800200400161506102830003f9a0a58b8012cbfeed403d68506ff963423dc63e1efdb622139e0e1af875ee8d072228fcb15eb65e1623fa8bebc54b4bef4008f5c818965cb962e5c8936c481000001532f1a0000b5a45831e2c78b1f5ed843e68000

theorem checked3 : Covered area3 :=
  Masks.Cover.packed hubs3 (by decide +kernel)

def exteriorArea : Nat := ((area0 ||| area1) ||| (area2 ||| area3))

theorem complete : Covered exteriorArea :=
  ((checked0.join checked1).join (checked2.join checked3))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,0,1⟩ ⟨1,2,3⟩ true 1 &&& exteriorArea = Palette.area ⟨0,0,1⟩ ⟨1,2,3⟩ true 1 := by decide +kernel

end Seven.GateStar.Joint.F262

namespace Seven.GateStar.Bank

theorem r001123414 : AllLabels ⟨0,0,1⟩ ⟨1,2,3⟩ ⟨4,1,4⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs001N.fits Hubs123F.fits Hubs414F.fits Hubs001N.sound Hubs123F.sound Hubs414F.sound true 1 Joint.F262.selected Joint.F262.complete

end Seven.GateStar.Bank
