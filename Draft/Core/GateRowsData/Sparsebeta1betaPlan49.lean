module

public import Draft.Core.GatePointBits
public import Draft.Core.GateChunkBits

@[expose] public section

/-! # Single-request tests for the signed exterior colours -/

namespace Seven.GateBits.Sparsebeta1betaPlan49

open GateTable PointBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def codes788 : Array Nat := (wordBlock 8 60 0x6500000065000000000000000000000065000000650000000000000000000000e3000000e30000000000000000000000e3000000e300 ++
      wordBlock 8 4 0x0).toArray
def d788 : Chart :=
  let commands : Array Action := #[.empty, .directed (.low 1) (.low 5), .directed (.high 2) (.low 2)]
  ⟨[.tip,.tip,.run,.mark,.run,.mark],[2,14,49,14,49,14],(wordBlock 2 60 0x808000008080000040400000404 ++
      wordBlock 2 4 0x0).toArray.map (fun i => commands[i]!)⟩

def b788_0 : List Nat := wordBlock 24 12 0x9308ae9308768f2fef8f2fe184aaaf84aa787f5f5c7f5f4078308a78303a72769a727698
theorem h788_0 : d788.checked b788_0=true := by decide +kernel

def bad788 : List Nat := b788_0
theorem ok788 : d788.checked bad788=true :=
  h788_0

def codes790 : Array Nat := (wordBlock 8 60 0x2fcb00002fcb00002fcb00002fcb00002fcb00002fcb00002fcb0000e3000000e3000000e3000000e3000000e3000000e3000000e3000000e300 ++
      wordBlock 8 4 0x2fcb).toArray
def d790 : Chart :=
  let commands : Array Action := #[.empty, .directed (.low 1) (.low 5), .directed (.high 4) (.low 4), .directed (.low 5) (.low 1)]
  ⟨[.tip,.tip,.mark,.run,.run,.mark],[2,14,14,49,49,14],(wordBlock 2 60 0xe0e0e0e0e0e0e0404040404040404 ++
      wordBlock 2 4 0xe).toArray.map (fun i => commands[i]!)⟩

def b790_0 : List Nat := wordBlock 24 60 0x8516a3824ae482438f8243818243738243497e28477e254e7c36427c35fc7b11847ac6b476dc9a753c1a753bfe753bf0753be27372e06fca206dca346d250a6d24ee6d24e06d24d2689c02689be6689b846895646892ef6888376883af6881b5688003687fcb68627a685e8d685d75685d67685b7d682a346825e568226366d26365f84a658337321ce8321a3a3083ae2aa65b2a31992a2c3d1cef041cc9721bda881ae39e1adb940e77890e64f1078701073bdd ++
      wordBlock 24 12 0x939b3b9395b291053290f27e904d3a904d108c506b8c45598abb7b8a961389cc2b89cbd7
theorem h790_0 : d790.checked b790_0=true := by decide +kernel

def bad790 : List Nat := b790_0
theorem ok790 : d790.checked bad790=true :=
  h790_0

def codes794 : Array Nat := (wordBlock 8 60 0xe3000000e30000000000000000000000e3000000e3000000000000e3000000e30000000000000000000000e3000000e30000000000000000 ++
      wordBlock 8 4 0x0).toArray
def d794 : Chart :=
  let commands : Array Action := #[.empty, .directed (.low 1) (.low 5)]
  ⟨[.tip,.tip,.run,.mark,.run,.mark],[2,14,49,14,49,14],(wordBlock 1 60 0x88008811001100 ++
      wordBlock 1 4 0x0).toArray.map (fun i => commands[i]!)⟩

def b794_0 : List Nat := wordBlock 24 6 0xc69447bbe127aeb0222ccf29263e631a1304
theorem h794_0 : d794.checked b794_0=true := by decide +kernel

def bad794 : List Nat := b794_0
theorem ok794 : d794.checked bad794=true :=
  h794_0

def codes796 : Array Nat := (wordBlock 8 60 0xe300002f00e300000000e300e30042004200e300cb0000000000000000000000e300002f00e300000000e300e30042004200e300cb00 ++
      wordBlock 8 60 0x2fad0000002f00002fcb0000adcb00002fcb000000cb0000cbcb0000000000002fad0000002f00002fcb0000adcb00002fcb00000000 ++
      wordBlock 8 8 0xcb0000cbcb).toArray
def d796 : Chart :=
  let commands : Array Action := #[.empty, .directed (.high 5) (.low 5), .directed (.low 1) (.low 6), .different .zero (.low 2), .directed (.low 6) (.low 1), .directed (.low 5) (.high 5)]
  ⟨[.tip,.tip,.mark,.mark,.mark,.run,.mark],[2,14,14,14,14,49,14],(wordBlock 3 60 0x10102000410618408000000010102000410618408 ++
      wordBlock 3 60 0x25004021029021001009000025004021029021000 ++
      wordBlock 3 8 0x1009).toArray.map (fun i => commands[i]!)⟩

def b796_0 : List Nat := wordBlock 25 60 0x9020044806232402f90c44e49571a8c2b863095ab9e6ad5c9156ae1a2b56dc15a6f54a1b7ff489c08a44535520f67e907ae7483d3da41e70520b2828ce4d8436bd6a19d759057a7a80b0054000e91f25654e7d35073e88234f1d1960d088b0266a56b9042b5bef15ade08ad6e40569c0d2aa92492ea93095eeda499d1420b41a10211bc7eb5f839ff8c1cfed10d4e6a068cc9032e7691682640a3a9604ef66e20b5780ecbaf076544839042e1a2b160b4053839a2281cc7ce0e61c3 ++
      wordBlock 25 40 0xea0eab750754ba7a5ddbd7cd3deae55ed2ec7b683731b41906da006d6cffc33665cd5b31e56d98f2a6cc7933663c95b2f8eed08f42e847a034199f5a0ccf4d052c7e8296173565fd9ab2b8cd559d66aa9df2ce7bf96738bcb32a2e59938329aed394d73fca635ee531656ec883d75f39ebaf93c566cd3ab365d9593a2c
theorem h796_0 : d796.checked b796_0=true := by decide +kernel

def b796_1 : List Nat := wordBlock 26 60 0x903d87a40d150902164a306a498c1a7862b98cc89f12ae27c48189e7bf627797989de45e272f7b89cb9c626e34789af79626bd83899cf9e264d59898094625dccd8504222140074823f2c6083b0b820c186081b8b8206c6e07c4a581ea76607a9d881ea73607a9cc81c53f5f749b37dd23a9f24dc07c935b1f227e87c89bb1f202647c6dd71f1b6987c644e5f16c547c51b41f1460c7c35911f0afc47c22cf1eb865d76962e9da3dee7552859d4e9747538fb9d4d97c75360b1d42ac2750757dd41d5c ++
      wordBlock 26 29 0x3168450c5825aef9788ebe54916dc97adb4fd6d2d23384b015b52c00794a8e7d329899f5a5ac906869512a0681c2802948933efae4cfa6090f9b72426d46907f40241fcba907617241d736906c9a241b1b290636964141269046e8a40f744
theorem h796_1 : d796.checked b796_1=true := by decide +kernel

def bad796 : List Nat := (b796_0 ++ b796_1)
theorem ok796 : d796.checked bad796=true :=
  (PointBits.Chart.checked_append _ h796_0 h796_1)

def codes798 : Array Nat := (wordBlock 7 60 0x6500000470000047000006500000650000047000004700000000000000000000000000000000000000000000000000000000 ++
      wordBlock 7 4 0x65).toArray
def d798 : Chart :=
  let commands : Array Action := #[.empty, .directed (.low 2) (.high 2), .directed (.high 2) (.low 2)]
  ⟨[.tip,.tip,.run,.mark,.run,.mark],[2,14,49,14,49,14],(wordBlock 2 60 0x20101020201010000000000000000 ++
      wordBlock 2 4 0x2).toArray.map (fun i => commands[i]!)⟩

def b798_0 : List Nat := wordBlock 22 6 0xb10542616298237159c28951aba0dcdf4
theorem h798_0 : d798.checked b798_0=true := by decide +kernel

def bad798 : List Nat := b798_0
theorem ok798 : d798.checked bad798=true :=
  h798_0

def codes802 : Array Nat := (wordBlock 8 60 0x87870000000000008787000000000000878700000000000087870000000000e300000000000000e300000000000000e300000000000000e30000 ++
      wordBlock 8 4 0x0).toArray
def d802 : Chart :=
  let commands : Array Action := #[.empty, .directed (.low 1) (.low 5), .directed (.high 3) (.low 3)]
  ⟨[.tip,.tip,.mark,.run,.run,.mark],[2,14,14,49,49,14],(wordBlock 2 60 0xa000a000a000a0010001000100010 ++
      wordBlock 2 4 0x0).toArray.map (fun i => commands[i]!)⟩

def b802_0 : List Nat := wordBlock 24 9 0x902f3f8980217c31f96033635834c14b490c20337a1066230a0838
theorem h802_0 : d802.checked b802_0=true := by decide +kernel

def bad802 : List Nat := b802_0
theorem ok802 : d802.checked bad802=true :=
  h802_0

def codes804 : Array Nat := (wordBlock 8 60 0x870000008700000087000000870000008700000087000000870000e3e30000e3e30000e3e30000e3e30000e3e30000e3e30000e3e30000e3e3 ++
      wordBlock 8 4 0x87).toArray
def d804 : Chart :=
  let commands : Array Action := #[.directed (.low 1) (.low 5), .empty, .directed (.high 3) (.low 3)]
  ⟨[.tip,.tip,.mark,.run,.run,.mark],[2,14,14,49,49,14],(wordBlock 2 60 0x565656565656565050505050505050 ++
      wordBlock 2 4 0x56).toArray.map (fun i => commands[i]!)⟩

def b804_0 : List Nat := wordBlock 24 21 0x9119d98ae4c97ad0cc6b9a726af8e56a290531ba22317be32ea5e62b95a529853d29695f26dabe244ea91c96be1c746b17547b15d5bf072a25068fef056b90
theorem h804_0 : d804.checked b804_0=true := by decide +kernel

def bad804 : List Nat := b804_0
theorem ok804 : d804.checked bad804=true :=
  h804_0

def codes818 : Array Nat := (wordBlock 8 60 0xc10d0000c10d0000c10d0000c1000000c1000000c1000000c100000000e3000000e3000000e3000000e3000000c1000000c1000000c1000000c1 ++
      wordBlock 8 4 0xc10d).toArray
def d818 : Chart :=
  let commands : Array Action := #[.directed .zero (.low 4), .empty, .directed (.low 1) (.low 5), .directed (.low 4) .zero]
  ⟨[.tip,.tip,.run,.run,.mark,.mark],[2,14,49,49,14,14],(wordBlock 2 60 0x535353515151515656565654545454 ++
      wordBlock 2 4 0x53).toArray.map (fun i => commands[i]!)⟩

def b818_0 : List Nat := wordBlock 24 33 0x85c231753a686d64966970b369273367955967709966929e66245e2bed332b565f246a012442f520f81e1d2d521d2ba41d2adc168fbd1641a5107ef50f1bd30f1a2f0f195108527108130a08116c08109a04af5202dda502051700fd1d00cdb1009464
theorem h818_0 : d818.checked b818_0=true := by decide +kernel

def bad818 : List Nat := b818_0
theorem ok818 : d818.checked bad818=true :=
  h818_0

def codes823 : Array Nat := (wordBlock 8 60 0x0 ++
      wordBlock 8 60 0xa1000000000000000000000000000000000000000000000000 ++
      wordBlock 8 8 0x0).toArray
def d823 : Chart :=
  let commands : Array Action := #[.empty, .directed .zero (.low 5)]
  ⟨[.tip,.tip,.mark,.mark,.mark,.mark,.mark],[2,14,14,14,14,14,14],(wordBlock 1 60 0x0 ++
      wordBlock 1 60 0x1000000 ++
      wordBlock 1 8 0x0).toArray.map (fun i => commands[i]!)⟩

def b823_0 : List Nat := wordBlock 19 3 0x10930e11f74224b
theorem h823_0 : d823.checked b823_0=true := by decide +kernel

def bad823 : List Nat := b823_0
theorem ok823 : d823.checked bad823=true :=
  h823_0

end Seven.GateBits.Sparsebeta1betaPlan49
