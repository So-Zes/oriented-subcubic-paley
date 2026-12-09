module

public import Draft.Core.GatePointBits
public import Draft.Core.GateChunkBits

@[expose] public section

/-! # Single-request tests for the signed exterior colours -/

namespace Seven.GateBits.Sparsebeta1betaPlan48

open GateTable PointBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def codes752 : Array Nat := (wordBlock 8 60 0x470000652f0000652f00000047000000470000652f0000652f0000e3e30000e3e36500e3e36500e3e30000e3e30000e3e36500e3e36500e3e3 ++
      wordBlock 8 4 0x47).toArray
def d752 : Chart :=
  let commands : Array Action := #[.directed (.low 1) (.low 5), .empty, .directed (.high 2) (.low 2), .directed (.low 5) (.low 1), .directed (.low 2) (.high 2)]
  ⟨[.tip,.tip,.run,.mark,.run,.mark],[2,14,49,14,49,14],(wordBlock 3 60 0x24c25325324c24c253253240240440440240240440440 ++
      wordBlock 3 4 0x24c).toArray.map (fun i => commands[i]!)⟩

def b752_0 : List Nat := wordBlock 24 60 0x84ac7084aa937f6d807e13477e131d7dc3937d7caf79dbc7796bb8796b9c7832be78307c762ac67628a07628847628767628687277dc7276c27173e07172d47172c67172b871728e6fbe726f04706f04626b6e076b48836b22ff6ab2736a90026a1f7669d46e69aeea693cd66888e968636567f2d967a7d166ecff65ba5f318a903119082e74be2e0d702aa537299fe928cfff27b94d1c25041ad1b218c6a6171170064493054564043691033697022f96012c15 ++
      wordBlock 24 21 0xc54c73c17406b1a35a96851d96850f965ed695f5c2930f8d8f405b8e06af8e06938ddeea8dbccf87b86487b68787b66b87b65d87b64f870c04870bcc86e586
theorem h752_0 : d752.checked b752_0=true := by decide +kernel

def bad752 : List Nat := b752_0
theorem ok752 : d752.checked bad752=true :=
  h752_0

def codes754 : Array Nat := (wordBlock 8 60 0x878700000000000087870000000000008787000000000000000000000000000000000000000000000000000000000000000000000000 ++
      wordBlock 8 4 0x8787).toArray
def d754 : Chart :=
  let commands : Array Action := #[.empty, .directed (.high 3) (.low 3)]
  ⟨[.tip,.tip,.mark,.run,.run,.mark],[2,14,14,49,49,14],(wordBlock 1 60 0x30303000000000 ++
      wordBlock 1 4 0x3).toArray.map (fun i => commands[i]!)⟩

def b754_0 : List Nat := wordBlock 23 6 0x344e0f68809dd0be16c59af94adaa9c5540
theorem h754_0 : d754.checked b754_0=true := by decide +kernel

def bad754 : List Nat := b754_0
theorem ok754 : d754.checked bad754=true :=
  h754_0

def codes764 : Array Nat := (wordBlock 8 60 0xe300a900e300a900e300a900000000000000000000000000000000000000e3000000e3000000e3000000e3000000e3000000e3000000e3000000e300 ++
      wordBlock 8 4 0xe300a900).toArray
def d764 : Chart :=
  let commands : Array Action := #[.empty, .directed (.low 1) (.low 5), .directed (.high 3) (.low 3)]
  ⟨[.tip,.tip,.run,.run,.mark,.mark],[2,14,49,49,14,14],(wordBlock 2 60 0x484848000000000404040404040404 ++
      wordBlock 2 4 0x48).toArray.map (fun i => commands[i]!)⟩

def b764_0 : List Nat := wordBlock 24 36 0xc6433dc32f69bd296ebc22d2b11823af0aeb969718966c36930aa18f43878e07cf8dd79686e78c84b34684b2f27f60b47e15647d8f6779e50578479478476a72953a7294f46fcf826b87436b86876b7bcf6a3b066a2b9f6a2af2697c2f68a070689fe1689a85679869661076
theorem h764_0 : d764.checked b764_0=true := by decide +kernel

def bad764 : List Nat := b764_0
theorem ok764 : d764.checked bad764=true :=
  h764_0

def codes769 : Array Nat := (wordBlock 8 60 0xc300c3000000000000c3000000000000000000 ++
      wordBlock 8 60 0x2d2d000000000000000000002d000000000000000000 ++
      wordBlock 8 8 0x0).toArray
def d769 : Chart :=
  let commands : Array Action := #[.empty, .directed (.low 1) (.low 6), .directed (.low 6) (.low 1)]
  ⟨[.tip,.tip,.mark,.mark,.mark,.mark,.mark],[2,14,14,14,14,14,14],(wordBlock 2 60 0x1100040000 ++
      wordBlock 2 60 0xa0000080000 ++
      wordBlock 2 8 0x0).toArray.map (fun i => commands[i]!)⟩

def b769_0 : List Nat := wordBlock 24 18 0xa5aff69ebe229a59699481618c6f9f88aebe85c2ba7fd6be7c56325a84ae4a267841cefa3187e229477b211e1818c6a61091ba0873ee
theorem h769_0 : d769.checked b769_0=true := by decide +kernel

def bad769 : List Nat := b769_0
theorem ok769 : d769.checked bad769=true :=
  h769_0

def codes770 : Array Nat := (wordBlock 8 60 0xe3000000e3e30000e3e30000e3000000e300000000e3000000e30000e3000000e3000000e3000000e30000000000000000000000e3000000e300 ++
      wordBlock 8 60 0x650000006500000000650000006500e3006500e3006500004700000047000000650000006500e3004700e300470000006500000065000000e300 ++
      wordBlock 8 8 0x0).toArray
def d770 : Chart :=
  let commands : Array Action := #[.empty, .directed (.low 1) (.low 6), .directed (.high 2) (.low 2), .directed (.low 2) (.high 2)]
  ⟨[.tip,.tip,.run,.mark,.mark,.mark,.mark],[2,14,49,14,14,14,14],(wordBlock 2 60 0x40505040401010404040400000404 ++
      wordBlock 2 60 0x808020212120c0c08084c4c080804 ++
      wordBlock 2 8 0x0).toArray.map (fun i => commands[i]!)⟩

def b770_0 : List Nat := wordBlock 26 60 0x858d50e12b3a984ac88612ac0184aa9e60fe4bc829fafe0a77177f6c051fd843e7dcf39deaed9779daed5e0c87e7831ee9e0c4aa7830f99dcae09772a8d5d8cb787632925d894b1758e975d12cb57278b49c9dfc272778e9c9db2a7181c79c606ec7171a71c02a886fbec69b9790c6e5d1d1b432606ae9c75a8207c68462758d73ba59fbb99399e551dfe5d84c8ee509a4abc12c754048ca84122ed3048bb340b2c4a02c9ed40b27b20258f6c07a66d01e909807a421012d404025d94004bbec009a91 ++
      wordBlock 26 18 0xb90382ecf89dbab880f695819da1b68de7a8ae795fd4364c3c6593095923f566d8f3fa9e3cc5ed8dedeae23337b87c89421f1f8987bfd861b99a0
theorem h770_0 : d770.checked b770_0=true := by decide +kernel

def bad770 : List Nat := b770_0
theorem ok770 : d770.checked bad770=true :=
  h770_0

def codes772 : Array Nat := (wordBlock 8 60 0xe300e300e3000000e300e300e3e300e300e3006900e300e300e3006900 ++
      wordBlock 8 60 0x870000002f870000878700002f000000878700002f00000000000000002f000000000000002f0000870000002f000000870000002f0000000000 ++
      wordBlock 8 8 0x870000002f87).toArray
def d772 : Chart :=
  let commands : Array Action := #[.empty, .directed (.low 3) (.high 3), .directed (.low 1) (.low 6), .directed (.low 6) (.low 1), .directed (.high 3) (.low 3)]
  ⟨[.tip,.tip,.mark,.run,.mark,.mark,.mark],[2,14,14,49,14,14,14],(wordBlock 3 60 0x2082002082410408410408 ++
      wordBlock 3 60 0x2001c024018024018000003000003020018020018000 ++
      wordBlock 3 8 0x2001c).toArray.map (fun i => commands[i]!)⟩

def b772_0 : List Nat := wordBlock 25 60 0xda15886d0116b67d4f9a27300d1391e689b0e344d855a26be4d135c8689a74344d219a2549bd110446881cdf440b5fa1ff8fd0ff50e87fa1743fcb7a1fe15d0ff03e85f25f42f497a175b3d0ba1ce85d00742e75ba17383d0b951e85a01678fb8d03f8487343452b734895b6f60adaad85695c32b22e4121e2e69033434813b9a3ff23d1f630e8c1880420ef31cde780e65db05700842b74a315b7a34ad81b656487d2ab9091424f94758c74399a1a19092f0c1fc1c3b1c5c1cf81e ++
      wordBlock 25 40 0xfc5091fe27b5ff13623f896bffc4b5d7e12edff09765f800aafbb54d7c6f7ebe1c675f0e2aef87154fc38a9be1c549e1bac2edcb0ff56d82bab313dd580e2eab5b975582ebaaac05d4ee1aea76ab753a91ba9d305d4b7ccea14cff25417b7e29e1b4ec56da6b736d330bb6982edb49a5cda496f6d23f3b691c8db48b36
theorem h772_0 : d772.checked b772_0=true := by decide +kernel

def b772_1 : List Nat := wordBlock 26 59 0x317d15cc5e1952faaacdbe852f6d32512b063ccac0ae1aa60c136820c64939cb364e7209939b8d64e699d93972d64e547393951c24e0968936f98e4dbe60934a1424144de905122a4144879051212414481903b62231f1e78c7c7863142698c50386313e958c4eb063115d78c4433e3110c98c31706307ab989c3e66270f5389c3d36270f4889c3d1e26a13d882705e1452ca8243e76090e158243546090bc9823b82608a2d78224c2608330f820a15e081d9f81ff5de07d26c7e2a32df8a5bb
theorem h772_1 : d772.checked b772_1=true := by decide +kernel

def bad772 : List Nat := (b772_0 ++ b772_1)
theorem ok772 : d772.checked bad772=true :=
  (PointBits.Chart.checked_append _ h772_0 h772_1)

def codes776 : Array Nat := (wordBlock 8 60 0x4700000047000000470000004700000000000000000000000000000000000000e3000000e3000000e3000000e3 ++
      wordBlock 8 4 0x0).toArray
def d776 : Chart :=
  let commands : Array Action := #[.directed (.low 1) (.low 5), .empty, .directed (.low 2) (.high 2)]
  ⟨[.tip,.tip,.run,.run,.mark,.mark],[2,14,49,49,14,14],(wordBlock 2 60 0x555555565656565555555554545454 ++
      wordBlock 2 4 0x55).toArray.map (fun i => commands[i]!)⟩

def b776_0 : List Nat := wordBlock 22 6 0xb6db1a8fec95d7ba442f5908a9c812aa9
theorem h776_0 : d776.checked b776_0=true := by decide +kernel

def bad776 : List Nat := b776_0
theorem ok776 : d776.checked bad776=true :=
  h776_0

def codes778 : Array Nat := (wordBlock 8 60 0xe3e30000000000000000000000000000e3e30000e300000000e30000e3e30000e3e30000e300000000e30000e3e30000e3e3 ++
      wordBlock 8 60 0x2f000000a9000000a9000000000000002f000000a90000a9a9e300a900e300a9a9e300a9000000a9a9e300a900e300a9a9e300a90000000000 ++
      wordBlock 8 8 0xa900000000).toArray
def d778 : Chart :=
  let commands : Array Action := #[.directed (.low 1) (.low 6), .empty, .directed (.high 4) (.low 4), .directed (.low 6) (.low 1)]
  ⟨[.tip,.tip,.mark,.mark,.run,.mark,.mark],[2,14,14,14,49,14,14],(wordBlock 2 60 0x555550555555505154505051545050 ++
      wordBlock 2 60 0x5756565557565a191a195a191a1955 ++
      wordBlock 2 8 0x5655).toArray.map (fun i => commands[i]!)⟩

def b778_0 : List Nat := wordBlock 25 60 0x607d5a2ea18496f3bc8ae8146552ee2aa1457d4ae2fea570f34db3d925a77ad279a5e73fcb039225c1c91190ddd9b86ad410317ff217a1300bcb8ce3a94680ef17906abebc355c5e1aae2a0c51a00628cf43141e41696050b49dd052233429101a148807093d67849e52820dcba106d9706325d03192dc18a7da0c51a20533628299afc148d6a0a45ef042525820fe3410716e0645570322a9018adfc0c53f404381c02195e8107c340463ce021c720107c500012740007ae000252 ++
      wordBlock 25 40 0xed84d8f6be6a7b0f1ddd83631ec186af5388bba9997dd4358cea0a717483a279befd3cdf4d8e6fa0cf2f9b87935d79c38714e0c4f8705e7737ed949bf6b22df284e6f929db7c9055be46a2df22ef6e513f36e78b5b73acedb9be26d53a736a7541b52a8cda01ee6cfe493665a8db31c96d7817231c7f998d47a0c6a38a
theorem h778_0 : d778.checked b778_0=true := by decide +kernel

def b778_1 : List Nat := wordBlock 26 50 0xba39006dec211b51ffe6d333bfaaf60eea9baefa7e23ae97b459a4344ae8ac44fa12729e81231b90624a64135aa89b757e2610dd87935ee1c4043870bdd61a330b858626e160de3851c502146fae851bbaa146e26851af6a11fe2b83fc3ce0fe63b83dbdbe09cb968272b4209c94b82071ae08170f81f103207a8f9816bb6df185cb7c3b801e692b97921605e27849789cbb5de5dd977955c9db0e4976c3615db0b39
theorem h778_1 : d778.checked b778_1=true := by decide +kernel

def bad778 : List Nat := (b778_0 ++ b778_1)
theorem ok778 : d778.checked bad778=true :=
  (PointBits.Chart.checked_append _ h778_0 h778_1)

def codes780 : Array Nat := (wordBlock 7 60 0x4700000470000047000004700000000000000000000000000000000000000000000000000000000 ++
      wordBlock 7 4 0x0).toArray
def d780 : Chart :=
  let commands : Array Action := #[.empty, .directed (.low 2) (.high 2)]
  ⟨[.tip,.tip,.run,.run,.mark,.mark],[2,14,49,49,14,14],(wordBlock 1 60 0x111100000000 ++
      wordBlock 1 4 0x0).toArray.map (fun i => commands[i]!)⟩

def b780_0 : List Nat := wordBlock 22 3 0x2f676a95712d849cc
theorem h780_0 : d780.checked b780_0=true := by decide +kernel

def bad780 : List Nat := b780_0
theorem ok780 : d780.checked bad780=true :=
  h780_0

end Seven.GateBits.Sparsebeta1betaPlan48
