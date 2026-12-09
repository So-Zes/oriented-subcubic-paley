module

public import Draft.Core.GatePointBits
public import Draft.Core.GateChunkBits

@[expose] public section

/-! # Single-request tests for the signed exterior colours -/

namespace Seven.GateBits.Sparsebeta1betaPlan115

open GateTable PointBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def codes2360 : Array Nat := (wordBlock 8 60 0x65000000000000000000000065000000650000000000000000000000e3000000e30000a1e30000a1e3000000e3000000e30000a1e30000a1e30000 ++
      wordBlock 8 4 0x650000).toArray
def d2360 : Chart :=
  let commands : Array Action := #[.empty, .directed (.low 1) (.low 5), .directed .zero (.high 4), .directed (.high 2) (.low 2)]
  ⟨[.tip,.tip,.run,.mark,.run,.mark],[2,14,49,14,49,14],(wordBlock 2 60 0x300000303000001010909010109090 ++
      wordBlock 2 4 0x30).toArray.map (fun i => commands[i]!)⟩

def b2360_0 : List Nat := wordBlock 24 18 0xb9adaca83df7a31d4260a68f5cb23b516b0b5061b74f9f3e4f53114d990a44f4a741eb9040f18d40ccd13e3b8e3c28f43a0ba8399ab8
theorem h2360_0 : d2360.checked b2360_0=true := by decide +kernel

def bad2360 : List Nat := b2360_0
theorem ok2360 : d2360.checked bad2360=true :=
  h2360_0

def codes2362 : Array Nat := (wordBlock 8 60 0xe3000b000b000ba100000000e300000000000000e30000000000000000000000e3000b000b000ba100000000e300000000000000e30000 ++
      wordBlock 8 60 0xb000000000000000b000000000000000b000b000000000000000000000000000b000000000000000b000000000000000b000b00000000 ++
      wordBlock 8 8 0x0).toArray
def d2362 : Chart :=
  let commands : Array Action := #[.empty, .directed (.low 1) (.low 6), .directed .zero (.high 5), .directed (.high 5) .zero]
  ⟨[.tip,.tip,.mark,.mark,.mark,.run,.mark],[2,14,14,14,14,49,14],(wordBlock 2 60 0x1333801000100000133380100010 ++
      wordBlock 2 60 0x3000300033000000300030003300 ++
      wordBlock 2 8 0x0).toArray.map (fun i => commands[i]!)⟩

def b2362_0 : List Nat := wordBlock 25 60 0x62e9e6b05b9557e7732b985a25cafadadcb0f1670574af691155a59729b96d94965f49cc9e44d383f2689a792d8df89493e4462e28a30dcbd0fedb285c41d3ff3ef9fda03cf74fde77d82638ea3c1be86f0cdad98635268307c8117bb0c4ba9f005cb9122a8c5d1520610a5cbfc4a1b0e20205d0fff5507cc1543c7a191c2e1b0cfdaf86388043179be13a75409cde984ae96a1fbe5b0dd09f06e81e032dd04196d590b9d8005421102a0fc212d5250851c9033e39c14f7d00685d8 ++
      wordBlock 25 40 0x8864b6c353d8a18c7eb0a31398487b7c241da60eeae105944382c36c405d981fa21d0fade2c7a59e93cbd451e3aa70f051d07822363ba30a9dd1304ed6fc0759e823a341d9c96c16e4b29a7143c1b8a0d3dc09a44de220b6f0d3336fbd3db370bed613116ac99d3564cd5a74a0ad3a50269c70533f782d9fbc0acf9aa5
theorem h2362_0 : d2362.checked b2362_0=true := by decide +kernel

def b2362_1 : List Nat := wordBlock 26 60 0x5ffed817f483b5f7444d7d157f5f228b17c8a2a5f228897c8a205e1ac71744d395bf9f056db50559bcae565dc0f597703165dc06597700964bffd58e0a81632b5858ca2a55fd91e57ded455d9b4556fd4355b13f5555c479510ba653b63a94b244c528e69148fcac523b2654806e8512bd4143200a503a90540e2344fcefe13adbe04e2a4912fde344b19cd52bbe644ad1d6d2a0ddb4a837692a0dcf4a8373927fe4c49b878d26644d497174525c07a492bc9d23f393478ab551bf81944cb4a511d628 ++
      wordBlock 26 14 0xc5c6a9f171a99be9fa46fa7e75b056642c1595863b4cb58a6db5620ebe583adb360a34298269706097aed8033a4
theorem h2362_1 : d2362.checked b2362_1=true := by decide +kernel

def bad2362 : List Nat := (b2362_0 ++ b2362_1)
theorem ok2362 : d2362.checked bad2362=true :=
  (PointBits.Chart.checked_append _ h2362_0 h2362_1)

def codes2364 : Array Nat := (wordBlock 8 60 0xe3004700e30047000000000000000000e3004700e300470000000000000000 ++
      wordBlock 8 4 0x0).toArray
def d2364 : Chart :=
  let commands : Array Action := #[.empty, .directed (.low 2) (.high 2), .directed (.low 1) (.low 5)]
  ⟨[.tip,.tip,.run,.mark,.run,.mark],[2,14,49,14,49,14],(wordBlock 2 60 0x2121000021210000 ++
      wordBlock 2 4 0x0).toArray.map (fun i => commands[i]!)⟩

def b2364_0 : List Nat := wordBlock 23 12 0xc6eeaf87de62d0fa6d8266b9d0f652aaf011b2679f4a5f247e3440c7886a25a8c3e19
theorem h2364_0 : d2364.checked b2364_0=true := by decide +kernel

def bad2364 : List Nat := b2364_0
theorem ok2364 : d2364.checked bad2364=true :=
  h2364_0

def codes2368 : Array Nat := (wordBlock 8 60 0x8700e3008700e3008700e3008700e3008700e3008700e3008700e300e3000000e3000000e3000000e3000000e3000000e3000000e3000000e30000 ++
      wordBlock 8 4 0x8700e3).toArray
def d2368 : Chart :=
  let commands : Array Action := #[.empty, .directed (.low 1) (.low 5), .directed (.high 3) (.low 3)]
  ⟨[.tip,.tip,.mark,.run,.run,.mark],[2,14,14,49,49,14],(wordBlock 2 60 0x212121212121211010101010101010 ++
      wordBlock 2 4 0x21).toArray.map (fun i => commands[i]!)⟩

def b2368_0 : List Nat := wordBlock 23 27 0x18a6dbb1202be05037be5907741502e2785d9be85affc7f5822fa728e7cc4f5596c3fb2b15ae31f1ebfd8326b6726d3d8619fddda139bd3f5fa652018c8f7ee8c15271202a60e4d5417b6181d30f
theorem h2368_0 : d2368.checked b2368_0=true := by decide +kernel

def bad2368 : List Nat := b2368_0
theorem ok2368 : d2368.checked bad2368=true :=
  h2368_0

def codes2370 : Array Nat := (wordBlock 8 60 0xa187000000870000a187000000870000a187000000870000a187000000e300000087000b00e300000087000b00e300000087000b00e300000087000b ++
      wordBlock 8 4 0x870000).toArray
def d2370 : Chart :=
  let commands : Array Action := #[.directed (.high 4) .zero, .empty, .directed (.high 3) (.low 3), .directed (.low 1) (.low 5), .directed .zero (.high 4)]
  ⟨[.tip,.tip,.mark,.run,.run,.mark],[2,14,14,49,49,14],(wordBlock 3 60 0x8892898892898892898892c92882c92882c92882c9288 ++
      wordBlock 3 4 0x289).toArray.map (fun i => commands[i]!)⟩

def b2370_0 : List Nat := wordBlock 24 36 0xc3a850be3e19af51e960f9065e688059d32b5849415484365170624fa4194fa40d4b74ba4860e647479143013643013042268540663d3aad483aad3e3a3e952bbcb92522721fc3b91f78b11d80e51d6e2317eb9811b6d211914e10cdae1082a60926710913af08a87e0882fa
theorem h2370_0 : d2370.checked b2370_0=true := by decide +kernel

def bad2370 : List Nat := b2370_0
theorem ok2370 : d2370.checked bad2370=true :=
  h2370_0

def codes2378 : Array Nat := (wordBlock 7 60 0x19400000000000000000019400001940000000000000000000000000000000000000000000000000000000000000000000000000 ++
      wordBlock 7 4 0x194000).toArray
def d2378 : Chart :=
  let commands : Array Action := #[.empty, .directed (.high 2) (.low 2)]
  ⟨[.tip,.tip,.run,.mark,.run,.mark],[2,14,49,14,49,14],(wordBlock 1 60 0x400440000000000 ++
      wordBlock 1 4 0x4).toArray.map (fun i => commands[i]!)⟩

def b2378_0 : List Nat := wordBlock 23 6 0x298317d0f8f78c8b1914fbc2034463c4e1c
theorem h2378_0 : d2378.checked b2378_0=true := by decide +kernel

def bad2378 : List Nat := b2378_0
theorem ok2378 : d2378.checked bad2378=true :=
  h2378_0

def codes2380 : Array Nat := (wordBlock 8 60 0xe300000000000000e300e3000000000000000000e3000b000b000b0000000000e300000000000000e300e3000000000000000000e3000b000b000b ++
      wordBlock 8 60 0xb00e3000000000000000000000000000b00e300000000000b00e300000000000b00e3000000000000000000000000000b00e300000000 ++
      wordBlock 8 8 0xb00e3).toArray
def d2380 : Chart :=
  let commands : Array Action := #[.directed (.high 5) .zero, .empty, .directed (.low 1) (.low 6)]
  ⟨[.tip,.tip,.mark,.mark,.mark,.run,.mark],[2,14,14,14,14,49,14],(wordBlock 2 60 0x655566555564445565556655556444 ++
      wordBlock 2 60 0x554655555546554655465555554655 ++
      wordBlock 2 8 0x5546).toArray.map (fun i => commands[i]!)⟩

def b2380_0 : List Nat := wordBlock 25 60 0x6af976357c0f5abd5bed59df26a2b823515155a89deed3ba756935f1b48e3e5a02bd4d0133b6806eeb3f8d9d9ca77acdad99661fd032fb2396269a698539a462370a1f85a50b5d5a7fb7a93fdbd31fe9e54ff4f247c40b33be15c9df0adcef856c77c2b439ac2d964a1ccaa1c0452db4625082b101a21c80d10440607d20303c0fad9b478decc3c6f651e37b08f1bd807471c03856da19f8b10c6fa984fe12227f08b13f19589f8c944adebe256f5b12b7ac895bd543fd2801da146 ++
      wordBlock 25 40 0x82b608c1585560abd4cf41be17954a93c95155e3e00cf1eaa878f492bc77fb1e21ad4f06e2c77810c3bbf2e9dde3fced8a8e76c2983b5e9d1d998a0eb57d275a93a3ad1ee1d4dd66e91e357466e8ba31721d18b8ce8c5c37462df3a2a141d0ce3ce4ad3e7255a9b89e25dc4e426e047c66f0a85378326db7b3bed9ada7
theorem h2380_0 : d2380.checked b2380_0=true := by decide +kernel

def b2380_1 : List Nat := wordBlock 25 60 0xa293f9d14238a896ec544aa00a254ffd12a7ea8953e943b374a17d1850b3eba8133bb40972ea048e84fd257e7e8d613f41529f6f1a4b614da582c272c160e95e9ec4af2472578cdb2b5ccb9500354a7a156523f7d286edd937ba9c9bb40a4c9dc725bb2392624bc90645e442f8510d985886764c43306a1eba130ea91b86e090c349cee18e81b0c695186335142eecb61487470a4151851b4ac28cf9a13000f095d90840873c1e637e0ee03f07600d83b004c1d800e0ec001072516 ++
      wordBlock 25 40 0xc009bfe0043430016e57f4d97bf0e0ddf46b6ef904357c3f20bd01fd5e2cdf2f08b3766fd71b2e5f7d9517eec9956b64c439b1b294d8c9806c3ac97605ec1afd846d7ec21ebf11755f860bafc056d78b016baa0875bffc5add502d292ea2948e174a445ca51f7f5235cca90ff1348144fa408d0520310a8e769545e630
theorem h2380_1 : d2380.checked b2380_1=true := by decide +kernel

def b2380_2 : List Nat := wordBlock 25 7 0x60ecc3f0762518274f1c12a03605f9b3015acb80ad62
theorem h2380_2 : d2380.checked b2380_2=true := by decide +kernel

def bad2380 : List Nat := (b2380_0 ++ (b2380_1 ++ b2380_2))
theorem ok2380 : d2380.checked bad2380=true :=
  (PointBits.Chart.checked_append _ h2380_0 (PointBits.Chart.checked_append _ h2380_1 h2380_2))

def codes2382 : Array Nat := (wordBlock 8 60 0xa1000000a10000000000000000000000a1000000a100 ++
      wordBlock 8 4 0x0).toArray
def d2382 : Chart :=
  let commands : Array Action := #[.empty, .directed .zero (.high 4)]
  ⟨[.tip,.tip,.run,.mark,.run,.mark],[2,14,49,14,49,14],(wordBlock 1 60 0x220022 ++
      wordBlock 1 4 0x0).toArray.map (fun i => commands[i]!)⟩

def b2382_0 : List Nat := wordBlock 24 6 0x932bed932bc38f89448f89367fff2f7ffee9
theorem h2382_0 : d2382.checked b2382_0=true := by decide +kernel

def bad2382 : List Nat := b2382_0
theorem ok2382 : d2382.checked bad2382=true :=
  h2382_0

def codes2386 : Array Nat := (wordBlock 8 60 0xe3000000000000a1000000a100000000000000000000000000000000e3000000e3000000000000a1000000a1000000000000000000000000000000 ++
      wordBlock 8 60 0xa100000000000000000000000000000000000000000b00000000000000000000a10000000000000000000000000000000000000000e30000 ++
      wordBlock 8 8 0xb000000000000).toArray
def d2386 : Chart :=
  let commands : Array Action := #[.empty, .directed .zero (.high 5), .directed (.low 1) (.low 6), .directed (.high 5) .zero]
  ⟨[.tip,.tip,.mark,.mark,.mark,.run,.mark],[2,14,14,14,14,49,14],(wordBlock 2 60 0x200040400000002020004040000000 ++
      wordBlock 2 60 0x4000000000300000400000000020 ++
      wordBlock 2 8 0x3000).toArray.map (fun i => commands[i]!)⟩

def b2386_0 : List Nat := wordBlock 26 27 0x307997cbab7f06dfd5b8ac5ba7aac61daa301f7a5b437496d0c865b427b61ba9e98132365b0f5e560cfa6561dfb955ac1d507ce2d36e62c4b581ad1e48584642d450692d53ffdfc8fb66de3be55e8d711a33525d50d0a69d
theorem h2386_0 : d2386.checked b2386_0=true := by decide +kernel

def bad2386 : List Nat := b2386_0
theorem ok2386 : d2386.checked bad2386=true :=
  h2386_0

end Seven.GateBits.Sparsebeta1betaPlan115
