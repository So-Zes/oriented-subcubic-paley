module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs013NSound
public import Draft.Core.GateRowsData.Hubs414FSound
public import Draft.Core.GateRowsData.Hubs534FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F1933

def table : Masks.Tables := Masks.Tables.stored Hubs013N.chart Hubs534F.chart Hubs414F.chart
abbrev Covered := Masks.Cover ⟨2,686,2744⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x5e6e32307c1e0b, 0x5ce7d3a878260b, 0x68ae2548f8280f, 0x5e6481c0800602,
   0x31571aa8ea3e, 0x32573acd0c38, 0x32e92aecf40b, 0x31e54a402005,
   0x31b812a8ea3c, 0x6ab2e598e05224, 0x638fb3f9609044, 0x32d8e2a8b230]

def area0 : Nat := 0x8a2e7be16d67bf16f253b96666ab90c4b8a2e2a12bbeee109024059f025009414f4100102453094e049896ee19f00005918a28101022aa8b822a98b040408216cc4311488020108808316f01ac12501ac06a0100166262b8eb85b49ca85af14c04039aac4332aa8a8a90aeebb108c0a61ebc0b61a507bd0efc69e14c2538002252a802800000026ab149c5abbeaa5aeb6bc52700007be10c07b808a06be00005ab56bc4a356bd5af5484529

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x325719c4b23c, 0x3507abb15c10, 0x344729c0b01b, 0x35294b0d5238,
   0x31b7a2cd5470, 0x6a5023a8f0421e, 0x319702482005, 0x630ae3a8f0260b,
   0x33e82bd1760f, 0x3268a3b13692, 0x3558cb80fa5f, 0x3528e2b8e018]

def area1 : Nat := 0x10047383cec0000ca0c21000051004000001464100002451a16d008616f810b0fbc0864d6c5c5369cd731504184369cd2335e4002154055325a000a002c94b39edd733de834a79a897311044412028c6b086804a29e818a5cf47380a483ba108110c14401000000510040000014405b402105b404203ec02113591f3c18417481400e7838e16048ca000084823788de0000000270919d672d9dd677d1de673d449553429a5b6c39a0f68082

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x3544c240e04c, 0x5e6b3240e02c0a, 0x33e7a388ea3c, 0x33c919c0ae48,
   0x2f572aa8b006, 0x326742a92005, 0x59aa94c2410278, 0x31b490f02008,
   0x2e25d9e8e23e, 0x300701e0762f, 0x3527c3a1a20b, 0x355548e02006]

def area2 : Nat := 0xaa84111afc20a10562af8a3c4939006c93900c401b00e08200ac40d0020c2b0010c2b300e22e88b822c08200ae00b228a10584930000086125cc87124c092921e401921c487825e401000209310440000002493820a2002110ac688248448abe289a21a0a527f813802421bd82a6008000000000040010002009880a39f882629900001b4882c00080a40008004000000600900000000000000000000000028ce86f29ff80249f727da09d

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0x5f2f37432c9038, 0x60ae8701f44e21, 0x33e92accb21e, 0x354992b8e057,
   0x35463ab8e010, 0x679252c93c3c14, 0x6a51b2d0e04218, 0x2e2388f06806,
   0x2f349a489210, 0x3268e2a92475, 0x32d904715476, 0x31c703515c05]

def area3 : Nat := 0x35ac43110c6d2902d819db7ad96b21ad9ff64c08d326fd9cb000090424045343454100105000400000009006db72012ca110864311086c010002909841543914d153d14d05340411009108400014905341004001149444100804211000020000046109240080000249090000009041ff27989f70931db7759966d0000ca3328c4002414c0230841f206109f62348cd627b01b5118542500040241091005509466900a500419b40000001004

theorem checked3 : Covered area3 :=
  Masks.Cover.packed hubs3 (by decide +kernel)

def hubs4 : List Nat :=
  [0x355549e87014, 0x2bb552407014, 0x6a8ec71a80e871, 0x35471b4d5c70,
   0x35571ab92608, 0x35591c19c0a9, 0x352741d04203, 0x3197daa8ea3c,
   0x33e82b81185f, 0x32e82b9cf40d, 0x3558cb88ec69]

def area4 : Nat := 0x40010000001210004000020d0218a6820a2205a2b8085000000000000001210004020000402100000002087821c00029a0a6829a0a68082000000020052922aeb02100000a300010b2800013082ca121028e0100401000000010240000004009086800039e4a5a18048030008002208800830ac400200cc2b71b986e21098773009c5361cc00000000000800201000220129e120501808022800c028907e7be8e7a494845251e94d041

theorem checked4 : Covered area4 :=
  Masks.Cover.packed hubs4 (by decide +kernel)

def exteriorArea : Nat := ((area0 ||| area1) ||| (area2 ||| (area3 ||| area4)))

theorem complete : Covered exteriorArea :=
  ((checked0.join checked1).join (checked2.join (checked3.join checked4)))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,1,3⟩ ⟨5,3,4⟩ true 2 &&& exteriorArea = Palette.area ⟨0,1,3⟩ ⟨5,3,4⟩ true 2 := by decide +kernel

end Seven.GateStar.Joint.F1933

namespace Seven.GateStar.Bank

theorem r013534414 : AllLabels ⟨0,1,3⟩ ⟨5,3,4⟩ ⟨4,1,4⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs013N.fits Hubs534F.fits Hubs414F.fits Hubs013N.sound Hubs534F.sound Hubs414F.sound true 2 Joint.F1933.selected Joint.F1933.complete

end Seven.GateStar.Bank
