module

public import Draft.Core.GatePointBits
public import Draft.Core.GateChunkBits

@[expose] public section

/-! # Single-request tests for the signed exterior colours -/

namespace Seven.GateBits.Sparsebeta1betaPlan96

open GateTable PointBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def codes1572 : Array Nat := (wordBlock 8 60 0xa1000000a1000000000000000000000000000000000000000000000000000000a1000000a10000000000000000 ++
      wordBlock 8 4 0x0).toArray
def d1572 : Chart :=
  let commands : Array Action := #[.empty, .directed .zero (.low 4)]
  ⟨[.tip,.tip,.run,.mark,.mark,.run],[2,14,49,14,14,49],(wordBlock 1 60 0x110000001100 ++
      wordBlock 1 4 0x0).toArray.map (fun i => commands[i]!)⟩

def b1572_0 : List Nat := wordBlock 22 3 0x2b9e489397ad65bd3
theorem h1572_0 : d1572.checked b1572_0=true := by decide +kernel

def bad1572 : List Nat := b1572_0
theorem ok1572 : d1572.checked bad1572=true :=
  h1572_0

def codes1576 : Array Nat := (wordBlock 8 60 0xb0000000b000000000000a10b0000000b0000a10b0000a1a100000ba100a10ba10000000000000000000000a1000000a1000000a1000000a1 ++
      wordBlock 8 60 0xb000000000000a10b0000000b0000a10b0000a1a100000ba100a10ba10000000000000000000000a1000000a1000000a1000000a10000000b ++
      wordBlock 8 8 0xb0000000b).toArray
def d1576 : Chart :=
  let commands : Array Action := #[.directed .zero (.low 5), .empty, .directed (.low 5) .zero]
  ⟨[.tip,.tip,.mark,.mark,.mark,.mark,.run],[2,14,14,14,14,14,49],(wordBlock 2 60 0x565655525652505848555554545454 ++
      wordBlock 2 60 0x565552565250584855555454545456 ++
      wordBlock 2 8 0x5656).toArray.map (fun i => commands[i]!)⟩

def b1576_0 : List Nat := wordBlock 24 60 0x6e1fdb6dacd269d87069b8096924536870e56840be680059678fcd675aac671f4164bc815d98bd55ef65526b055114604af4444ae8f9487680486b354823ec42c45e3f58703ea3ea3de23d3de053379c17345b4f3454fe33369f3045e72b6adb2b648a2b4a5f21f83f20bd8c1fd6071efb2b1efa361c7d431c3cb41bf3731bc41e1ae3061aa5a31a1ff41a144719b47718f8e3167d8e165df21642071594f815246c0e56530c1bda07b88402032f01e633019853 ++
      wordBlock 24 40 0xc08944c063c0c003a3bfcdb0bfa82cbf4f86be6bf1bd85dfbb0830ba1694aa805ba82e0aa791fda77276a71ef4a701eaa6b6e2a61ae3a34a92a29675a1b2e0a11f77a0ccce9ea1b39b93b28d04388808b086711a866d4684666681e8a28175928171be7ca2207c2e767bc19b7bc07576114e72a8766f2416
theorem h1576_0 : d1576.checked b1576_0=true := by decide +kernel

def b1576_1 : List Nat := wordBlock 26 60 0x8d2981633c48b8ccbc1e32e4068c2c50e2d45c58b2f1b21f1b708687fa21882c5859d7da13f83284e1cf604ba2180c01760135c1800bdadffbe7d7efbea1fbc9b47eccf8dfaa5f97e949a5fa29347e5c791f6ce2c7bf9c71eee4af7a00441e47cb078cae61dd03d476a1841da3b24726ae9dc6728771518bdc257926f6084dbd5c0a6ba3bb9ae1ec46b4f6b1acf2966b17075ac372c6ae8225ab0a8e6a23479a7d1bb69d84bda73ba45da010159c6ba48154d8c6765a3112c38c3f8a430f6014c17ad2 ++
      wordBlock 26 23 0x2588d9295c97ae565a9e9583f7255e9b094e482a52c07394aa562521adb9457c5a507d9c93e745e4d1f6893206c24ba79f8f23fae39d4b68e686363995158e4c27e382a738d9415a3561ca
theorem h1576_1 : d1576.checked b1576_1=true := by decide +kernel

def bad1576 : List Nat := (b1576_0 ++ b1576_1)
theorem ok1576 : d1576.checked bad1576=true :=
  (PointBits.Chart.checked_append _ h1576_0 h1576_1)

def codes1578 : Array Nat := (wordBlock 8 60 0xa1a10000a100000000000000a12d0000a10b0000000b0000a10b000000a1000000a10000000000000000000000a10000a1000000000000000000 ++
      wordBlock 8 60 0xa100000000000000a12d0000a10b0000000b0000a10b000000a1000000a10000000000000000000000a10000a10000000000000000000000a10b ++
      wordBlock 8 8 0xa10b0000a1a1).toArray
def d1578 : Chart :=
  let commands : Array Action := #[.empty, .directed .zero (.low 5), .directed (.low 5) .zero, .directed (.high 6) (.low 1)]
  ⟨[.tip,.tip,.mark,.mark,.mark,.mark,.run],[2,14,14,14,14,14,49],(wordBlock 2 60 0x50400070602060101000001040000 ++
      wordBlock 2 60 0x40007060206010100000104000006 ++
      wordBlock 2 8 0x605).toArray.map (fun i => commands[i]!)⟩

def b1578_0 : List Nat := wordBlock 24 60 0x6ded3e6d16de68003d67c59661bcf0619dee5e1eb95dae345cad1e5c170e5b76465892ae57574557555b574b05532a35531eea51d2164d06d84bb2784ba5124b1d094a2b6d49127f47bb0f478d503ff40d3f5dfd3ebd353a8c28387e6a38700f35471835370434fbb5337c4b311f422e49172cd18d27325724d7fc24618120bfa7206f431dd3870cef8c0a794609b634098e020681eb05ebdb054b1304069603b63202091e01ddf8019a9f012a220127f301226f ++
      wordBlock 24 40 0xa5d7e5a55d50a5379ba536a6a458b3a3bd47a24b7b9da5209d959f9bd6b09b1b389a169b98096393a3eb93538790c0d190bfdc90bab18a96428881fc887b7a86e6e686dedc86c14d85f8ca84c99a82ac397fd3d07ef8147eaf587c9a787c724673fef272a2e972326472227a721ad271e85171e66771314e
theorem h1578_0 : d1578.checked b1578_0=true := by decide +kernel

def b1578_1 : List Nat := wordBlock 26 60 0x8b5ffd62c262b8adc65e125b86847ac22104de583ae21a09093c7ed5b71fa6a877e83f35f394d47c1ae41eebec97b140add8e9647551991d2c1d874816e1d17bb06e88ac9b941e76d8231db4c29f6cb7825adf9716b045dda841b467c1b119c88d667034c198939665eb5bd957da731a8e50c67e02319815cc65e3c318385cc60cf13165508c0893d3009a00be19482f58188ba54442e8bac8b945f22d83268b5e4682cfc41cb3d7302c44448ad7f8b2b5f994ad7b2429f5edca772682986320a5dd72 ++
      wordBlock 26 11 0x25609ed94a6ba25238559325afa4b5d2a9169872445ff48e6dbf63989a08cbfbf22f1497
theorem h1578_1 : d1578.checked b1578_1=true := by decide +kernel

def bad1578 : List Nat := (b1578_0 ++ b1578_1)
theorem ok1578 : d1578.checked bad1578=true :=
  (PointBits.Chart.checked_append _ h1578_0 h1578_1)

def codes1584 : Array Nat := (wordBlock 8 60 0x650000a10b0000a10b0000000000000000000000a1000000a100000065000000650000a10b0000a10b0000000000000000000000a1000000a1 ++
      wordBlock 8 4 0x65).toArray
def d1584 : Chart :=
  let commands : Array Action := #[.directed .zero (.low 4), .empty, .directed (.low 4) .zero, .directed (.high 2) (.low 2)]
  ⟨[.tip,.tip,.run,.mark,.mark,.run],[2,14,49,14,14,49],(wordBlock 2 60 0x575252555554545757525255555454 ++
      wordBlock 2 4 0x57).toArray.map (fun i => commands[i]!)⟩

def b1584_0 : List Nat := wordBlock 24 60 0x722b387149f66f16d16b48096afcf36a413c69d09b67e88c67c30130b8e7306dd130205a2e5e1c2a643c27eb8e27556225b3d823a69822114720bd492001921ffdbe1f48971e85931c78531c52c81b53a3181a5215248314255e141a1313ffd31367461260bf1029090e1bc90dab280da4d70cd18e0c39010a9c4e09bdc806c7f906c23b069501068cf70684ed067ce305d63a05d38c05c8d405c626055833054e0e036e09036b2a035dee03508803487e034322 ++
      wordBlock 24 24 0x95314f94e63994ce4c93c9c492d89f8ee44c8c66118bcfe58b8d498985908826a88689af8537cc847c1580f86380d2d8804c497fcc0b7c2a1579a493789dc678783b76db42729bd9
theorem h1584_0 : d1584.checked b1584_0=true := by decide +kernel

def bad1584 : List Nat := b1584_0
theorem ok1584 : d1584.checked bad1584=true :=
  h1584_0

def codes1594 : Array Nat := (wordBlock 8 60 0x870000a1000000008700a169a10000000000a169a1000000000000a100000000870000a1000000008700a169a10000000000a169a100000000 ++
      wordBlock 8 4 0xa100).toArray
def d1594 : Chart :=
  let commands : Array Action := #[.empty, .directed .zero (.low 4), .directed (.low 3) (.high 3), .directed (.high 3) (.low 3)]
  ⟨[.tip,.tip,.mark,.run,.mark,.run],[2,14,14,49,14,49],(wordBlock 2 60 0x30403190019000403040319001900 ++
      wordBlock 2 4 0x4).toArray.map (fun i => commands[i]!)⟩

def b1594_0 : List Nat := wordBlock 24 30 0x8663c985e56085e43a790e527702e177024e72637e71667b71658663fdaf5badc34eb80020899b207c351e8d301252b1120a571154940b36a90b1bdd0ac23a06f3ff06e94706e6ed06a6c706a419069e3f058abb0587e3058287
theorem h1594_0 : d1594.checked b1594_0=true := by decide +kernel

def bad1594 : List Nat := b1594_0
theorem ok1594 : d1594.checked bad1594=true :=
  h1594_0

def codes1596 : Array Nat := (wordBlock 8 60 0xa100000000000000a10000000000000000a100000000000000a1000000000000a100000000000000a10000000000000000a100000000000000a1 ++
      wordBlock 8 4 0x0).toArray
def d1596 : Chart :=
  let commands : Array Action := #[.directed .zero (.low 4), .empty]
  ⟨[.tip,.tip,.mark,.run,.mark,.run],[2,14,14,49,14,49],(wordBlock 1 60 0xdfdfefefdfdfefe ++
      wordBlock 1 4 0xf).toArray.map (fun i => commands[i]!)⟩

def b1596_0 : List Nat := wordBlock 24 9 0x92d8058b4bf67bb08a1f0f631ed4fb0fca040f73f70830ce07baa7
theorem h1596_0 : d1596.checked b1596_0=true := by decide +kernel

def bad1596 : List Nat := b1596_0
theorem ok1596 : d1596.checked bad1596=true :=
  h1596_0

def codes1602 : Array Nat := (wordBlock 8 60 0xb0000000b0000000b000069a100000000000069a1000000000000000b0000000b0000000b0000000b000069a100000000000069a100000000 ++
      wordBlock 8 4 0xb).toArray
def d1602 : Chart :=
  let commands : Array Action := #[.empty, .directed .zero (.low 4), .directed (.low 3) (.high 3), .directed (.low 4) .zero]
  ⟨[.tip,.tip,.mark,.run,.mark,.run],[2,14,14,49,14,49],(wordBlock 2 60 0x30303090009000303030309000900 ++
      wordBlock 2 4 0x3).toArray.map (fun i => commands[i]!)⟩

def b1602_0 : List Nat := wordBlock 24 36 0x85664f788ed17056ee3018a42fe05e29e30929d04722299621a0ec217112215e5020b1c61e3fe71a1a4e19bc8414b61212de7212c685127b7d1270400f2a000df3820d52ba0d04710cdeed0b03b109a2fc027280024faa022778017bab0173a101562701058400c7e200b520
theorem h1602_0 : d1602.checked b1602_0=true := by decide +kernel

def bad1602 : List Nat := b1602_0
theorem ok1602 : d1602.checked bad1602=true :=
  h1602_0

def codes1624 : Array Nat := (wordBlock 8 60 0xa92d0000000900000009000000000000a92d0000000900000009000000000000a92d0000000900000009000000000000a92d00000009 ++
      wordBlock 8 4 0x9).toArray
def d1624 : Chart :=
  let commands : Array Action := #[.directed (.high 4) .zero, .empty, .directed (.high 5) (.low 1), .directed (.high 4) (.low 4)]
  ⟨[.tip,.tip,.mark,.mark,.run,.run],[2,14,14,14,49,49],(wordBlock 2 60 0x555e5454555e5454555e5454555e54 ++
      wordBlock 2 4 0x54).toArray.map (fun i => commands[i]!)⟩

def b1624_0 : List Nat := wordBlock 24 60 0x2bd6a32acd5129b78829b3f3297188292744272f6e2695592686aa25ac37251e5b2310ff21f7a1216af22057d020014e1ff5211ee5401df0161c84bd1c73831be6d419b41819b08a18d2e41838cf17b6fb174fad1728ee15453e14b88f1285d311fc421021930ffaa90f938c0f1d8f0e143d0cfadf0c6e300ac9b209dc5e09cd96095a7107ef4a070a2506e8b406e5f806a45f065c050657eb05cc9a0596fb053feb053e8d04b1de042949033c0d029f51019e1f ++
      wordBlock 24 15 0x956c748c9c0b85f36e7eca70770ded7182c8319807316d8930542b2fc9f22fc77c2e5db32e51ab2dc39e2cda7c
theorem h1624_0 : d1624.checked b1624_0=true := by decide +kernel

def bad1624 : List Nat := b1624_0
theorem ok1624 : d1624.checked bad1624=true :=
  h1624_0

def codes1630 : Array Nat := (wordBlock 8 60 0x812d0000810900c30000000081090000812d0000810900c30000000081090000812d0000810900c30000000081090000812d0000810900c30000 ++
      wordBlock 8 4 0x8109).toArray
def d1630 : Chart :=
  let commands : Array Action := #[.empty, .directed (.low 1) (.high 5), .directed (.high 4) .zero, .directed .zero (.high 4), .directed (.high 5) (.low 1)]
  ⟨[.tip,.tip,.mark,.mark,.run,.run],[2,14,14,14,49,49],(wordBlock 3 60 0x1c01a04001a01c01a04001a01c01a04001a01c01a040 ++
      wordBlock 3 4 0x1a).toArray.map (fun i => commands[i]!)⟩

def b1630_0 : List Nat := wordBlock 24 60 0x963dda960594932a68932a068df5268dc6418b65648b64a083ab2d813c5680de8c7c1b7b7c1b4a743b0a6ca86451ab0651ab0443e8a243e8a13b372e3b372b31845e3025463009232fed002fd0dd2e82ab2e7f392b5cb629f59a29ec3929c6b529bd54294b8d26e75326e1c6242a812344de222fe722062d1c7a3d1a24a419f5bf19d99c19c6da1766f217653915cf47157bfc14d4b2149a510e43220de4f60ccb360720fa06c3300686d0064e8a059db5052d29
theorem h1630_0 : d1630.checked b1630_0=true := by decide +kernel

def bad1630 : List Nat := b1630_0
theorem ok1630 : d1630.checked bad1630=true :=
  h1630_0

end Seven.GateBits.Sparsebeta1betaPlan96
