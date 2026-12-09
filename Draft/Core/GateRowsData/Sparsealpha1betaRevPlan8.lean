module

public import Draft.Core.GatePointBits
public import Draft.Core.GateChunkBits

@[expose] public section

/-! # Single-request tests for the signed exterior colours -/

namespace Seven.GateBits.Sparsealpha1betaRevPlan8

open GateTable PointBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def codes851 : Array Nat := (wordBlock 8 60 0xe100e10000000000000000000000000000000000e100e100e100e1000000000000000043e143e100e100e10000000000000000 ++
      wordBlock 8 60 0x430043000f000f0000000000000000004300430000000000430043000000000000000000430043004300430000000000430043000f000f00000000 ++
      wordBlock 8 8 0x430043).toArray
def d851 : Chart :=
  let commands : Array Action := #[.empty, .directed .zero (.low 6), .directed (.high 1) (.low 1), .directed (.low 6) .zero]
  ⟨[.tip,.run,.mark,.mark,.mark,.mark,.mark],[2,49,14,14,14,14,14],(wordBlock 2 60 0x11000000001111000099110000 ++
      wordBlock 2 60 0x223300002200220000222200223300 ++
      wordBlock 2 8 0x22).toArray.map (fun i => commands[i]!)⟩

def b851_0 : List Nat := wordBlock 26 60 0x27578149d629d2765504a0b43d28465dca11f6d35b4094d73cfb35e9031104245526d1954b75c352de96d4d4d6553cbeed832685615351d8558cd616fc45858d976212e0d8879fd621ee4d8912390a9e7143091c51ada0586b6fbe1aebbd8712da21c62d4071ae4229368d8de4c5637dace0df881a37f8e90dfa84238c47cce32b7c38cb1e0e5878045ef9d9198592544c2595379f754fd6958aa2b66364df18d95c863e57f190d78d0c7d7d839676e76fc382123fe5873dfa68dfb727cd37ba9f05fb ++
      wordBlock 26 40 0x31bbd24c6f31d31e1bf4c9fdc132a7a1900f91d403f3c5011c8d40f6f8d040a8941070cd3a6b3d4eb8e6d3afaa74ecdb753b19334f32d693cdb1d4f375353e08cb5cf757575020a5d4ff841b309d07b99cc612f1250dd9d5437a495165f81462de2518c0b946327a518d31946ca2e51beb5546fadb5f461997d58b618d67bc63ebe5
theorem h851_0 : d851.checked b851_0=true := by decide +kernel

def b851_1 : List Nat := wordBlock 25 29 0x80210d5b52d62dab55172efe2b993fc5cca00aece37d78c83ebc64e35e33f9af1a2de54f3b32aaf715f5a4eafb5315f7b9376d0049b68270db7aebedd094b6ec279b7613e5c108bee0876f704603b824eb9528af519d6668e14dd
theorem h851_1 : d851.checked b851_1=true := by decide +kernel

def bad851 : List Nat := (b851_0 ++ b851_1)
theorem ok851 : d851.checked bad851=true :=
  (PointBits.Chart.checked_append _ h851_0 h851_1)

def codes852 : Array Nat := (wordBlock 7 60 0x10c04300000000000000000000000000000000000000000000000000000000 ++
      wordBlock 7 4 0x0).toArray
def d852 : Chart :=
  let commands : Array Action := #[.empty, .directed (.high 1) (.low 1)]
  ⟨[.tip,.run,.mark,.mark,.mark,.mark],[2,49,14,14,14,14],(wordBlock 1 60 0x500000000 ++
      wordBlock 1 4 0x0).toArray.map (fun i => commands[i]!)⟩

def b852_0 : List Nat := wordBlock 18 3 0x1ee14c1bdf90b7
theorem h852_0 : d852.checked b852_0=true := by decide +kernel

def bad852 : List Nat := b852_0
theorem ok852 : d852.checked bad852=true :=
  h852_0

def codes853 : Array Nat := (wordBlock 8 60 0xe1000000000000000000e100e100e100e10000000000000000006500e1006500e100e1000000e1000000e100e100e100e100e1000000e10000 ++
      wordBlock 8 60 0x65000000650065006500650065000fe10f000fe10fe10f0047e10f004700470065004700650000000f0000000f000000e1 ++
      wordBlock 8 8 0x0).toArray
def d853 : Chart :=
  let commands : Array Action := #[.empty, .directed .zero (.low 6), .directed (.high 2) (.low 2), .directed (.low 6) .zero, .directed (.low 2) (.high 2)]
  ⟨[.tip,.mark,.run,.mark,.mark,.mark,.mark],[2,14,49,14,14,14,14],(wordBlock 3 60 0x1000000041041000000081081040040041041040040 ++
      wordBlock 3 60 0x20020820820cb0cb2c42c4102102003003001 ++
      wordBlock 3 8 0x0).toArray.map (fun i => commands[i]!)⟩

def b853_0 : List Nat := wordBlock 26 60 0x3064d18c5adb62b43c58c69b7f2b941bcc7a5813ecfe64f019753c1c55cf565373a36a7d13b36444199011d4ac0412164916d2a648aa659414d7b55d9b9d43774d551f0cd3fafe1572f1ed7793353374048d28b5836da634dc01e435126e8d0b9cd334e820cd3a0b335de6ccd7c06335f024cd7c0c335f03cd15f3d3457d0cd194553465f54d197d63465f68d197db366a69cd9a9ac36721d0d9ca7536729e8d9ca7d36729fdf8b0328e1d0ce5a8b9aa3e57ae902bfba8b64caa40552ba2f1eaea7eaa ++
      wordBlock 26 40 0x107df2463762619082ac5cd79d183501c60f20d19431f46926ed1b50574715bcd162f4b4595b28210d8f080c8f021337f0856489215933c7614461d94cd8768c7d20ed050839af820e6bec839ecc29473f094f71b254a4949943952757814a178752964b94a9ad552443ad4a6d24724d166cb129862d50fd8b95e662f5e358bd8834
theorem h853_0 : d853.checked b853_0=true := by decide +kernel

def b853_1 : List Nat := wordBlock 23 23 0x894cacf596c9ee67546fa9ee0b11cff47624aacb4955ea853b6d090ffa122054248970a3d867749cbb6bf788a11f13a9822755a3d1a417b03b708090e0f998c1f336
theorem h853_1 : d853.checked b853_1=true := by decide +kernel

def bad853 : List Nat := (b853_0 ++ b853_1)
theorem ok853 : d853.checked bad853=true :=
  (PointBits.Chart.checked_append _ h853_0 h853_1)

def codes857 : Array Nat := (wordBlock 8 60 0xe10fe10f0043004300430043e10fe10fe10fe10f004300430043004300e100e100e100e10000000000000000000000000000000000e100e100e100e1 ++
      wordBlock 8 4 0xe10fe10f).toArray
def d857 : Chart :=
  let commands : Array Action := #[.directed .zero (.low 5), .empty, .directed (.high 1) (.low 1), .directed (.low 5) .zero]
  ⟨[.tip,.run,.run,.mark,.mark,.mark],[2,49,49,14,14,14],(wordBlock 2 60 0x336666333366664444555555554444 ++
      wordBlock 2 4 0x33).toArray.map (fun i => commands[i]!)⟩

def b857_0 : List Nat := wordBlock 24 60 0x5a27f422aa45218c3922bfb522bb4d2fb36d4d6fe95c2f6524bec924bef324ded5418df14197e54ff46d4f6a2a5e31e55e50f534451d433bcf4318644366af4363f851c40e5f1b6919933919937f19c8c327f81f28254b364a193681d3612a1b61976b1c36801c4a6839037837ee97476000476a8e476ae255bc8855c90ea138fa774f80b28648c180f88a11839a5ad5c4fee59bf754b9ecb473e03c83335d913be49f8158ae547fbbdd0c66274866896565b3d4 ++
      wordBlock 24 6 0x11806810ee83118b2011860d2e40194b4cc6
theorem h857_0 : d857.checked b857_0=true := by decide +kernel

def bad857 : List Nat := b857_0
theorem ok857 : d857.checked bad857=true :=
  h857_0

def codes859 : Array Nat := (wordBlock 8 60 0xe100000000000000e100000000000000e100000000000000e1000000e100000000000000e100000000000000000000000000000000000000000000 ++
      wordBlock 8 60 0xf000000000000000f008700000000008700870000000000870000006900000000000000690000000000000000 ++
      wordBlock 8 8 0x0).toArray
def d859 : Chart :=
  let commands : Array Action := #[.empty, .directed .zero (.low 6), .directed (.low 3) (.high 3), .directed (.high 3) (.low 3), .directed (.low 6) .zero]
  ⟨[.tip,.mark,.mark,.run,.mark,.mark,.mark],[2,14,14,49,14,14,14],(wordBlock 3 60 0x40000040000040000040040000040000000000000000 ++
      wordBlock 3 60 0x40000040c00030c0003002000002000000 ++
      wordBlock 3 8 0x0).toArray.map (fun i => commands[i]!)⟩

def b859_0 : List Nat := wordBlock 25 48 0x1a58929292cd4b9bf105d2a902ebacc1770280bc17505e56b02e4a401818174c496b25808453714f1218d05929c09a9a4e5b4d4cb1a6b91ad365ee69b7a7b4de2c1a680d4d39c272908ebd5166e9ac004b1684e4cb928975cb9cfae6fa9d74135eba54b75d4fdfae3763d5bfbd0bd426d7ef24844fa11e4d148d20d4a3a82f68d923cc6b5518983b44fbb461ab7b49a5c4f112e425e4
theorem h859_0 : d859.checked b859_0=true := by decide +kernel

def bad859 : List Nat := b859_0
theorem ok859 : d859.checked bad859=true :=
  h859_0

def codes861 : Array Nat := (wordBlock 7 60 0x10c043010c0430000000000000000000000000000000000000000000000000000000000000000000000 ++
      wordBlock 7 4 0x0).toArray
def d861 : Chart :=
  let commands : Array Action := #[.empty, .directed (.high 1) (.low 1)]
  ⟨[.tip,.run,.run,.mark,.mark,.mark],[2,49,49,14,14,14],(wordBlock 1 60 0x550000000000 ++
      wordBlock 1 4 0x0).toArray.map (fun i => commands[i]!)⟩

def b861_0 : List Nat := wordBlock 23 3 0x481d510fe06c3a74d
theorem h861_0 : d861.checked b861_0=true := by decide +kernel

def bad861 : List Nat := b861_0
theorem ok861 : d861.checked bad861=true :=
  h861_0

def codes871 : Array Nat := (wordBlock 7 60 0x4700000470000047000000000000000000000000000000000000000000000000000000000000000000000000000000000000 ++
      wordBlock 7 4 0x47).toArray
def d871 : Chart :=
  let commands : Array Action := #[.empty, .directed (.low 2) (.high 2)]
  ⟨[.tip,.mark,.run,.run,.mark,.mark],[2,14,49,49,14,14],(wordBlock 1 60 0x111000000000000 ++
      wordBlock 1 4 0x1).toArray.map (fun i => commands[i]!)⟩

def b871_0 : List Nat := wordBlock 22 3 0x884eb4410460fbba
theorem h871_0 : d871.checked b871_0=true := by decide +kernel

def bad871 : List Nat := b871_0
theorem ok871 : d871.checked bad871=true :=
  h871_0

def codes875 : Array Nat := (wordBlock 7 60 0x10c0430000000010c0430000000010c0430000000010c04300000000000000000000000000000000000000000000000000000000 ++
      wordBlock 7 4 0x0).toArray
def d875 : Chart :=
  let commands : Array Action := #[.empty, .directed (.high 1) (.low 1)]
  ⟨[.tip,.run,.mark,.run,.mark,.mark],[2,49,14,49,14,14],(wordBlock 1 60 0x505050500000000 ++
      wordBlock 1 4 0x0).toArray.map (fun i => commands[i]!)⟩

def b875_0 : List Nat := wordBlock 23 6 0x27230bcedbc2c12a5f838b9dbff8638236b
theorem h875_0 : d875.checked b875_0=true := by decide +kernel

def bad875 : List Nat := b875_0
theorem ok875 : d875.checked bad875=true :=
  h875_0

def codes876 : Array Nat := (wordBlock 8 60 0xc100008700000000c10000870000000000000000000000000000000000000000000000000000000000000000 ++
      wordBlock 8 4 0x0).toArray
def d876 : Chart :=
  let commands : Array Action := #[.empty, .directed (.high 3) (.low 3), .directed .zero (.low 5)]
  ⟨[.tip,.mark,.mark,.run,.mark,.mark],[2,14,14,49,14,14],(wordBlock 2 60 0x8100810000000000000000 ++
      wordBlock 2 4 0x0).toArray.map (fun i => commands[i]!)⟩

def b876_0 : List Nat := wordBlock 22 10 0x1c92b0ad61134733eb1afbac815eb25b3acac3eb306bacd71eb159f
theorem h876_0 : d876.checked b876_0=true := by decide +kernel

def bad876 : List Nat := b876_0
theorem ok876 : d876.checked bad876=true :=
  h876_0

end Seven.GateBits.Sparsealpha1betaRevPlan8
