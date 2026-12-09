module

public import Draft.Core.GatePointBits
public import Draft.Core.GateChunkBits

@[expose] public section

/-! # Single-request tests for the signed exterior colours -/

namespace Seven.GateBits.Sparsealpha1betaPlan6

open GateTable PointBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def codes879 : Array Nat := (wordBlock 8 60 0xa900a90043004300a900a90000000000000000000000000000000000e100e100e100e100e100e100e100e100e100e100e100e100e100e100e100e100 ++
      wordBlock 8 4 0x43004300).toArray
def d879 : Chart :=
  let commands : Array Action := #[.empty, .directed .zero (.low 5), .directed (.high 3) (.low 3), .directed (.high 1) (.low 1)]
  ⟨[.tip,.run,.mark,.run,.mark,.mark],[2,49,14,49,14,14],(wordBlock 2 60 0x88cc88000000004444444444444444 ++
      wordBlock 2 4 0xcc).toArray.map (fun i => commands[i]!)⟩

def b879_0 : List Nat := wordBlock 24 60 0xae543fac6021aa5e85aa5e82a8514aa436dda01c6d9f93c09f92389f91ba9f81a99f81a69f801e9f69db9f607f9eab459eaaf19e0f359c689d9bac5398c96395cbd194a42d9165878fab0d8dade98ba0b689937e878646878641831e74831e6f8317378316738313b7830d97828f0e828a2f81aca681ac1a815e9e7f58237d4aeb7d4ae579307577234374ecdd74ecd774eb8774e87774e77b74e46b74a534749261731a917319e97308d3668597664fef660a2a ++
      wordBlock 24 12 0xc70f26c5ec36c3b942c2672ebd81a2bc355abacd9eba92c5b6b189b33f89b0eccfaeda03
theorem h879_0 : d879.checked b879_0=true := by decide +kernel

def bad879 : List Nat := b879_0
theorem ok879 : d879.checked bad879=true :=
  h879_0

def codes883 : Array Nat := (wordBlock 8 60 0xe1000000e1000000e1000000e100000000000000000000000000000000000000 ++
      wordBlock 8 4 0x0).toArray
def d883 : Chart :=
  let commands : Array Action := #[.empty, .directed .zero (.low 5)]
  ⟨[.tip,.mark,.run,.run,.mark,.mark],[2,14,49,49,14,14],(wordBlock 1 60 0x88880000 ++
      wordBlock 1 4 0x0).toArray.map (fun i => commands[i]!)⟩

def b883_0 : List Nat := wordBlock 24 6 0xb8d7d9b8d27dabfc6fabec5ba1719ca166e4
theorem h883_0 : d883.checked b883_0=true := by decide +kernel

def bad883 : List Nat := b883_0
theorem ok883 : d883.checked bad883=true :=
  h883_0

def codes885 : Array Nat := (wordBlock 7 60 0x3280000328000032800003280000328000032800003280000000000000000000000000000000032e500032e500032e500032e5 ++
      wordBlock 7 4 0x3280).toArray
def d885 : Chart :=
  let commands : Array Action := #[.directed (.high 2) (.low 2), .empty]
  ⟨[.tip,.mark,.run,.run,.mark,.mark],[2,14,49,49,14,14],(wordBlock 1 60 0xdddddddffffcccc ++
      wordBlock 1 4 0xd).toArray.map (fun i => commands[i]!)⟩

def b885_0 : List Nat := wordBlock 24 12 0x85c05185c04c85bd337525587524087524026d5be36d5bd96d5a3f20e9e21077d0083c19
theorem h885_0 : d885.checked b885_0=true := by decide +kernel

def bad885 : List Nat := b885_0
theorem ok885 : d885.checked bad885=true :=
  h885_0

def codes902 : Array Nat := (wordBlock 8 32 0xc100c10000000000c100c100).toArray
def d902 : Chart :=
  let commands : Array Action := #[.empty, .directed .zero (.low 4)]
  ⟨[.tip,.run,.mark,.run,.mark],[2,49,14,49,14],(wordBlock 1 32 0xa0a).toArray.map (fun i => commands[i]!)⟩

def b902_0 : List Nat := wordBlock 20 3 0xc1358a2d7d8ae15
theorem h902_0 : d902.checked b902_0=true := by decide +kernel

def bad902 : List Nat := b902_0
theorem ok902 : d902.checked bad902=true :=
  h902_0

def codes1061 : Array Nat := (wordBlock 8 60 0xc10dc10dc10dc10dc143c143c143c1430000000000000000c100c100c100c100 ++
      wordBlock 8 4 0x0).toArray
def d1061 : Chart :=
  let commands : Array Action := #[.empty, .directed .zero (.low 4), .directed (.high 1) (.low 1), .directed (.low 4) .zero]
  ⟨[.tip,.run,.run,.mark,.mark,.mark],[2,49,49,14,14,14],(wordBlock 2 60 0x7777666600004444 ++
      wordBlock 2 4 0x0).toArray.map (fun i => commands[i]!)⟩

def b1061_0 : List Nat := wordBlock 24 60 0x4f3f5f4f3b8b4f2867468b4e421a734120db4110c741054b40d75b408a07403fc33ff4bb3fdb773fa9b33aafb337ef2a37e3ae37dc0637b5be32f5ee3214d631c9ce317ec62dad1228eb0628a24a2854f627dbfe27c50627b98a2773de2728d6271ee2234886223eea1d82ee1c86361bf1ae1ba6a61b5b9e1b361a1b1f221b13a61ae36a1ac58e19dc33114a860ec4560cce160cc97e0cb71e0caba20b0bf60af4fe0ae9820ae5ae0787af0770b7076e6b07653b ++
      wordBlock 24 40 0x9351b993279d8d44dd872c8586e17d868867864b6d856a55850ffd84f90584f46d84ed89811e3e7d1ac67d03ce7cf8527cf60676e3ce7698c67602b6758af275219e6da3c56a1f3d685d2a63de4263933a63483262b222612baa6114b261101a6109365b040253f6c35360b3527f9b523493517a874f6d4f
theorem h1061_0 : d1061.checked b1061_0=true := by decide +kernel

def b1061_1 : List Nat := wordBlock 24 53 0xc73632c6bd3ac4d276c4bb7ec4b002c47fc6c461eac4155ac380d2c335cac2eac2bfd6f9bfc001bfbdb5bfb485b6a9e1b69862b66a72b665dab6537ab3fb1db02595aff7a5afe0adaf94e1af8591af49d9aefed1aeb0b9ae68c1a8095da7be55a72845a67b75a6472da54219a3405da334e1a306f1a3031d9cd3cd95e20595b041957e7d94e86d94d85994ccdd949eed94519994075593bc4d93610993558d
theorem h1061_1 : d1061.checked b1061_1=true := by decide +kernel

def bad1061 : List Nat := (b1061_0 ++ b1061_1)
theorem ok1061 : d1061.checked bad1061=true :=
  (PointBits.Chart.checked_append _ h1061_0 h1061_1)

def codes1066 : Array Nat := (wordBlock 8 60 0xa10ba10ba10ba10ba10b0000a10ba10ba10ba10ba10ba10b0000000000000000000000000000a1a1a100000000000000a100000000000000 ++
      wordBlock 8 60 0xb00000000000000000000000000000000000000000000000000000000000000000000a10b0000 ++
      wordBlock 8 8 0x0).toArray
def d1066 : Chart :=
  let commands : Array Action := #[.empty, .directed .zero (.low 5), .directed (.low 5) .zero]
  ⟨[.tip,.mark,.mark,.mark,.mark,.mark,.mark],[2,14,14,14,14,14,14],(wordBlock 2 60 0x6666606666660000000540004000 ++
      wordBlock 2 60 0x20000000000000000060 ++
      wordBlock 2 8 0x0).toArray.map (fun i => commands[i]!)⟩

def b1066_0 : List Nat := wordBlock 23 60 0x8239dd0249ce0373bc06cef80d547019b3e01713bf7d227e96dcfd2aa9fa3cd3f46d67dc07cfa5ab9f4a313e92167d1f94f97b29e8709bc8ed276809ce7a59dceb1539c9da73412ee62641cbf20b8ff0665625ecac3b190ae1b056a3573e2cae7bad536cd278f874b80548b22e9164322262e64463ac88c6acf5a8f1b184e32b6f4656c90b92e395d7de26ee444ddbdc8aceb111bfb223770368bf8690c50bce87179c882c20ec550630aa070 ++
      wordBlock 23 40 0xc0d72f748ecedebb5dbb743b709776e008eb7fdb56fd6aadf63d5be34aa1b75540a82a802a54df37a8e99f51c6fea35e8546984a8ced3517822a2838d4430ba5cb134aca7e954d052a7b6a54a7349c24a9375452607ea3fee747d22a8f7afd1e8dda3ccc144796e88723d107c5a20af342ac86
theorem h1066_0 : d1066.checked b1066_0=true := by decide +kernel

def b1066_1 : List Nat := wordBlock 24 60 0xb56e8eb54226b538f6b4b482abeb1aa759aaa7599ba7597da6c30da46571a33f719dec6a9dec5b9dec3d9cbf219c23b59b0a919a649593e88d919d798f31b68f31a78f31898cd6ba8ba53e8b179a88da0983697a8133b97fecc27b29ed76f6f276732576585975dc7975162d74aec6701d7e701cba7019aa7018e66eaaee6e577a6e3fbe6d317a6936876934ff6932b3692edf65c0b365aa7f65806363592361b40b619b8b6193e361615b6159b360ad6f608bbf ++
      wordBlock 24 40 0xcfb871cf8e55cd6715cc67f9cc6735cc6361cc5ec9cc47d1cbf485cbc1fdcba1d5cb6f4dcb6d01cabb61ca99b1ca7989ca6a11c8a7e1c73861c731a5c5e55dc5c535c592adc58e15c412f1c4122dc40e59c409c1c3b835c377e5be3ae9be2d21be1ac1bd0721bc54dabc51cabc4d32bc4ae6ba5fbfb9f48f
theorem h1066_1 : d1066.checked b1066_1=true := by decide +kernel

def b1066_2 : List Nat := wordBlock 24 49 0xe4716ae46466e4311ae41285e3ee89e3ed01e3eab5e3e6e1e3ae39e2c6f6e2a792e26742e24d3ae248a2e183e9e170bae08e25df2332dee2e2dec8dadec506dd5df2dd5ae2dd564add53fedd285adb2061db1421daeac9daac01daa82dda8ee9da7a3dda5951da26e6d8d916d8b2b1d83211d7fc79d7bdb1d7bb65d73896d34479d342f1d340a5d33cd1d249bed21426cfcea5
theorem h1066_2 : d1066.checked b1066_2=true := by decide +kernel

def bad1066 : List Nat := (b1066_0 ++ (b1066_1 ++ b1066_2))
theorem ok1066 : d1066.checked bad1066=true :=
  (PointBits.Chart.checked_append _ h1066_0 (PointBits.Chart.checked_append _ h1066_1 h1066_2))

end Seven.GateBits.Sparsealpha1betaPlan6
