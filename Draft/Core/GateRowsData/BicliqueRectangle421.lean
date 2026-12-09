module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs001NSound
public import Draft.Core.GateRowsData.Hubs150FSound
public import Draft.Core.GateRowsData.Hubs441FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F421

def table : Masks.Tables := Masks.Tables.stored Hubs001N.chart Hubs150F.chart Hubs441F.chart
abbrev Covered := Masks.Cover ⟨2,686,2744⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x33a722ace401, 0x356763213a02, 0x3568b1c87608, 0x33a99c747604,
   0x33a8b3c9b864, 0x3488eb915039, 0x3518eb95c87a, 0x3568b3907202,
   0x3566b1ccd63d, 0x34f9746990ab, 0x33a761909204, 0x63ae5721d82008]

def area0 : Nat := 0xe9bbf76edd7f3ff5ebb7b35ecf7f3a79bfe7ffbfef9da2d7f4ffcfbb4f547ffbe2fbf7bfefefbdbef5fdf220000000001a3d7e7c60f68fe5dbb45800195edf7bff37dffddd9bfffc063ebfffff69ffcfcffa237e31ffa46efdb377ecf9d386dedd7a3fece9ebffcc5fdf3e74ebd9d2f51eed3d50f7efcecfdef9aeaef6fbd7f7c8800000000068f5f9f183da01976ed16000657b59effeff5bf776fffff0003effffffffff3ff7ff01f8f76

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x31664274c255, 0x351a0aad0e36, 0x3187a2ad506b, 0x31d398f47220,
   0x3568eb595049, 0x33e72b90c83d, 0x2f3591ac4615, 0x35075a48f43d,
   0x35692469ba65, 0x31d733213a02, 0x31672248b201, 0x32e6ea1c4420]

def area1 : Nat := 0xe80117fbff7f3e008df7b45fc6801afdb8d731006ffd7c6ee7e017fffe14786014effba77c600e6a7ffafefc02377fc1ff000208066005a80000000010a800ffaffd5fa300731eaf90a180067cfe03b80009fedf7dffa42a9ffafff9f9d227dfd9fe5e7c7bf7e64cc48413f7f1b09f805ffffbf4899d73bfef9d7fc00329ffeffbf0001dfb06fd3ff1a01c9900a0000004a9c2f6ea1ebff57e0c00007ab0003f000df1b807e52176fbfff80

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x1ab394e202, 0x31d4e9c87204, 0x3083e9385423, 0x31d75b85485d,
   0x3518ec694c3e, 0x1ab46ce83d, 0x35682b20e639, 0x33a4ea28f232,
   0x34f642491a49, 0x3486b310d615, 0x6ac76390ec4008, 0x3016eae5465c]

def area2 : Nat := 0x6bd327701ffe7ffef9200f0e9ebf7e5c07f72e8a5f9e019defa87fb7011b74fca7eb80efddfedd1b407bfefc03c7c03fbf79d57c600020ff89fe780fdfc031eddc02ffc00000c2030e8fff405101d407b00d8180a639a7465d007469edd3f4c0007a1af7f97030401aedfe70001fbeadfedeed9093faffe7ce9b20bb7ccd67cf7bf01fdb000030665ff180e383fe27f9e0006d01d66f3fb6da0001e980001f8075014407501ef97fcc0007f

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0x321642913a55, 0x31d64284aa3b, 0x2e6391387623, 0x31e84320721a,
   0x32c76331503a, 0x2e656a00ec24]

def area3 : Nat := 0xe8032720001710008322000e1e809b24a00033c04f9e0006e1e034cf460025f018bfa3015f4805135000d8140489e00001fe03fc10c0278000000000001b8001cc0004c6c07a7fa00000000000000003601932000001a00260402020ec03c48014003201f93004082a017ff80dd39a009598011234c04106028c0f201e8b012347b01ff30072442800000051a00000000000000000000000003b00f45800001a0000000286000077fa00000

theorem checked3 : Covered area3 :=
  Masks.Cover.packed hubs3 (by decide +kernel)

def exteriorArea : Nat := ((area0 ||| area1) ||| (area2 ||| area3))

theorem complete : Covered exteriorArea :=
  ((checked0.join checked1).join (checked2.join checked3))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,0,1⟩ ⟨1,5,0⟩ true 0 &&& exteriorArea = Palette.area ⟨0,0,1⟩ ⟨1,5,0⟩ true 0 := by decide +kernel

end Seven.GateStar.Joint.F421

namespace Seven.GateStar.Bank

theorem r001150441 : AllLabels ⟨0,0,1⟩ ⟨1,5,0⟩ ⟨4,4,1⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs001N.fits Hubs150F.fits Hubs441F.fits Hubs001N.sound Hubs150F.sound Hubs441F.sound true 0 Joint.F421.selected Joint.F421.complete

end Seven.GateStar.Bank
