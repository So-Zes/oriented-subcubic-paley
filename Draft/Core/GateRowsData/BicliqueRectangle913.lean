module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs004NSound
public import Draft.Core.GateRowsData.Hubs021FSound
public import Draft.Core.GateRowsData.Hubs141FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F913

def table : Masks.Tables := Masks.Tables.stored Hubs004N.chart Hubs021F.chart Hubs141F.chart
abbrev Covered := Masks.Cover ⟨2,686,2744⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x3338421cb839, 0x316843756423, 0x31d723218064, 0x34f8eb918039,
   0x2b2559c8b815, 0x1ab2750023, 0x34f6b3011c79, 0x34f92389366b,
   0x33a8e9c8b800, 0x34f87bc9d64e, 0x66ceb61990c64e, 0x3568eb00d608]

def area0 : Nat := 0xd047fbdff76b68fe340000002bb2ffed109ff8d59500000000003fddfe77fa7fefc0000000000dd67fcfffbefa70000000de0dfff3e59beece7c0000002a32fee7f9fb5affbf00000000000e9800013c9fee40004d82b98fe48000cff3ffa0000000fe63f99b8cbfbeffffac62041598fee4000fb7bfb7a508000000379afec9bc6fff8686ffc0000fe66392fffbff1e7194d0fe67f99ca4bfcefefef424d83089feec690fffb6d9

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x35687b918072, 0x3546a1d07a2a, 0x3568a3217c01, 0x31d6b238e432,
   0x3538f3e5ca02, 0x35699b910e2a, 0x2dd391706a03, 0x353942b4ec01,
   0x33a72274c639, 0x34f719aca62e, 0x319691cc7a2a, 0x3328d391807f]

def area1 : Nat := 0x3481c047443f08f433f30c0007407fd9ffb4403ffecbc20000101f907fefb08df6bff8c000d00c9d8969ffe7fffd2c20003fb369458412403fb3fe0c000820fbd93d0c5007e8e18300004a46527dabb08dded4304000ffb7bf1e0b5002e2ce8a20002a23e77dfef3aafff32aa800030865a1ffabfaa348ffea00000000041d64fa2f4134a283246df4110b6b8000504f38a1480080e7d6b6300013e100005a4ffbd1a47fbae2a7186da6

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x18b2ac802a, 0x34f87aace439, 0x31d559d86401, 0x35672aacc802,
   0x31e6ea751461, 0x3518d3951874, 0x31c722890e53, 0x34f6b300c820,
   0x2d5601d49c17, 0x3388f0ec6a01, 0x3538eb7d8664, 0x31c66b009c1b]

def area2 : Nat := 0xe805083fede9a6f28f395aec34115047f35b69c613de5e19012440104e55c253a80c3132470911046883620beb3fbcc6902007693785f0834a47ef3ffc7fb50003fb70008100b65ff91c6156d1820000400036d3ce860a0000352504900005d53005c4265940491b4c0003fd4ff50d2800000006913d07df53fff34a27940000000300f529ff54388ed100006303c07ffa7ffcb4a4000c48c9280001d94ffbe1855f510012cb10054610080

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0x35187ad4e443, 0x19d4593a01, 0x19d4593a02, 0x34f8eb595610,
   0x35687aac9c20, 0x34e7fb20c80b, 0x3384e204722a, 0x33687b59723c,
   0x34f398c81004, 0x34f8ab00d624]

def area3 : Nat := 0xf39fa0dd104084f31c000e837ac2d017ee753858c2fc2d529b30b885ee0dde19097c856f8f6a7e034641630bc47fa1f60bbb0ff8d6a1d0005787c87fe3ffc7ca37fc742110802a13fe3a70800000014e14300000f83c2105f800005f80000000076000024110000000000000000000008a48000db4c000000024000000000003527000000000017955f540001e800000000360c61c00000035e500000000003797dfdc000dfdc0000000000

theorem checked3 : Covered area3 :=
  Masks.Cover.packed hubs3 (by decide +kernel)

def exteriorArea : Nat := ((area0 ||| area1) ||| (area2 ||| area3))

theorem complete : Covered exteriorArea :=
  ((checked0.join checked1).join (checked2.join checked3))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,0,4⟩ ⟨0,2,1⟩ true 1 &&& exteriorArea = Palette.area ⟨0,0,4⟩ ⟨0,2,1⟩ true 1 := by decide +kernel

end Seven.GateStar.Joint.F913

namespace Seven.GateStar.Bank

theorem r004021141 : AllLabels ⟨0,0,4⟩ ⟨0,2,1⟩ ⟨1,4,1⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs004N.fits Hubs021F.fits Hubs141F.fits Hubs004N.sound Hubs021F.sound Hubs141F.sound true 1 Joint.F913.selected Joint.F913.complete

end Seven.GateStar.Bank
