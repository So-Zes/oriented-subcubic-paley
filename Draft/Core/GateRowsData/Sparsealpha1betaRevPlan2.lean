module

public import Draft.Core.GatePointBits
public import Draft.Core.GateChunkBits

@[expose] public section

/-! # Single-request tests for the signed exterior colours -/

namespace Seven.GateBits.Sparsealpha1betaRevPlan2

open GateTable PointBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def codes365 : Array Nat := (wordBlock 8 60 0xe100e100e100e100e100e1000000000000000000e100e100e100e100e125e12500000000e125e12500000000e143e14300000000e100e10000000000 ++
      wordBlock 8 60 0x4300430000000000430043000000000000000000000000004300430043004300430043000000000000000000000000000f000f000000000000000000 ++
      wordBlock 8 8 0x4300430043004300).toArray
def d365 : Chart :=
  let commands : Array Action := #[.empty, .directed .zero (.low 6), .directed (.high 1) (.low 1), .directed (.low 1) (.high 1), .directed (.low 6) .zero]
  ⟨[.tip,.run,.mark,.mark,.mark,.mark,.mark],[2,49,14,14,14,14,14],(wordBlock 3 60 0x2082082080000002082082cb0002cb00028a000208000 ++
      wordBlock 3 60 0x410000410000000000410410410000000000820000000 ++
      wordBlock 3 8 0x410410).toArray.map (fun i => commands[i]!)⟩

def b365_0 : List Nat := wordBlock 26 60 0x73f194dcfc6a473f1a9dcfd15f73f705dcfe67b73fc4cdcff18773ec38dd006a37401ac5d0074b7401bddd0118574046bdd01c137409b2dd03183740c75dcffc3f824b84609433b82537ce094e3382538e60958ab82563c60963a98248c4e0978d38260e2e0983a7826105e0983d1826390e098e8982663b6099941826b9ae096e619f048927c12499f0493a7c1d069f09e527c27be9f0f4ba7c47bc9f01db27c5d109f1755a7c67e49f1f4aa7c7d549f1f6a27c7d7e9f220327c92c49f24bba7c529e ++
      wordBlock 26 40 0xa5b447694cea1c1ecb85af06217b55851ed56177b5ae0df08a7f7c312cdf0e1777c3bee5f105037c336769f05fdb548e26d5aee1b626d1ed89cddb593425b330318bd8f562fc86a8bf22fa32e8358d65a2a323d0c9aebcb2a5214cb82b73dbf58cc7f5f5f9fdd51f7f75526035a1e813e4f600f4458e99996e6bcc5c8e5cc9c78225
theorem h365_0 : d365.checked b365_0=true := by decide +kernel

def b365_1 : List Nat := wordBlock 26 50 0x12241ac496ffb22157988aa05e167e78c5a1a0b43119510cb61c4535631150b242ada498aba97676fc3760eca5b83b29860ef539845a61e118d8b8470c8e11cc0d8478cd6119efd921dbf648f79d93b432e4ed39592b27f59a7e95873dfaa8b2509a2c943a8b2fc4a3245528c99bea330a328cf1aea33f2128cb8d0bfb0e7aff2ecec0ac82302b2a2bfd5539a2d2ce7a1e1065f4081a4bace6936461a4d929e95d989
theorem h365_1 : d365.checked b365_1=true := by decide +kernel

def bad365 : List Nat := (b365_0 ++ b365_1)
theorem ok365 : d365.checked bad365=true :=
  (PointBits.Chart.checked_append _ h365_0 h365_1)

def codes366 : Array Nat := (wordBlock 8 60 0xc100c10000000000c100c10000000000000000000000000000000000c100c100 ++
      wordBlock 8 4 0x0).toArray
def d366 : Chart :=
  let commands : Array Action := #[.empty, .directed .zero (.low 5)]
  ⟨[.tip,.run,.mark,.mark,.mark,.mark],[2,49,14,14,14,14],(wordBlock 1 60 0xa0a0000a ++
      wordBlock 1 4 0x0).toArray.map (fun i => commands[i]!)⟩

def b366_0 : List Nat := wordBlock 22 12 0xa7dedb22c96c8bb8aa963faa6b5f6e58fcc03ef40d8de09ff782bd1e11b26c8fd6
theorem h366_0 : d366.checked b366_0=true := by decide +kernel

def bad366 : List Nat := b366_0
theorem ok366 : d366.checked bad366=true :=
  h366_0

def codes367 : Array Nat := (wordBlock 8 60 0xe100e100e1000000e1000000e100e100e100e100e100e100e100e100e100e100e100e100e1000000e1000000e100e100e100e1000000000000000000 ++
      wordBlock 8 60 0x6547000065470000c6e4e100c6e4e10065470000654700000000000000000000e100e100 ++
      wordBlock 8 8 0xfe100000fe1).toArray
def d367 : Chart :=
  let commands : Array Action := #[.empty, .directed .zero (.low 6), .directed (.low 2) (.high 2), .directed (.high 2) (.low 2), .different (.low 1) (.low 6), .different (.high 2) (.low 5), .directed (.low 6) .zero]
  ⟨[.tip,.mark,.run,.mark,.mark,.mark,.mark],[2,14,49,14,14,14,14],(wordBlock 3 60 0x208200200208208208208208208200200208208000000 ++
      wordBlock 3 60 0x680680b08b08680680000000208 ++
      wordBlock 3 8 0x31031).toArray.map (fun i => commands[i]!)⟩

def b367_0 : List Nat := wordBlock 26 60 0xc1b6f4f06dc97c1b756f06d987c1b7e9f06e06bc1b84bf06e37bc1b8f0706deabc1b7abb06deb1c1b7ad306df37bdc3deafaad9cbeae152fb2e3cbebb7b303ec8ac51bf4f14f71fc53fb1f08a891c7704b708d23fc22eb1f08bad1c2503bf09433bc37d14f1dd7c3c77dfaf1e383bc78604f165689c3c6c970f1ef9c3eda171782aec5f94df17e56fc5f9eef17e87fc5f8f9f17ea07c5fae3f17ebe3c5fb14f17ed17c5fa49717e927c5fa4ab17e92fc5fa73f1c022bc5180b65feef9992a8fe6e20cb ++
      wordBlock 26 40 0xb204902c813c8b205232c814b6b205542c810a9b2042aac810aeb2042bec810feb20eed2c8a230b22ad82b4210fb1497d6ccfd43b344acecd6873b34cb6ec5b6e1b16ede6c64c2db797e5f044a2ac127087051a67c147bfeec7d52bd5202af54a56be7d5eaed6655bb4b45aed2d1cbb6a2aeedad43bc95e8ef67967c1a89b706db63
theorem h367_0 : d367.checked b367_0=true := by decide +kernel

def b367_1 : List Nat := wordBlock 26 60 0x789e8c5f58d507d88d81f6525580a83f5ff334f84806820e7f0f85c94b62f100d8dd150637562d8eecd0639185d92dcf7258aaf39574fea59d713967bbd99f1d2868ec6d593260d64cee699347f564d198997f0076b056ad93bc1d64f565d93d1ad64f71b5a8d6096748199a907f5653ae1994e843653f72995088d6b8c7b9a2835564a400d92a58d64ac14a93cb22aad240ecafcadac8a2bab1f73dac7dd0ab25d58ac984b2c7475baef0292c3f9d6b1f75c6c80c20b2036a2c80eb2b203fd2c80b5c ++
      wordBlock 26 29 0x2165bb108bce064d07318c390c83c23229e1318a4967632412a0c580483c2b740f0b2683c8f92913e6b144faa151b67c14c6656936eab0506d05541b661542d8d563eeb85d4668183a1a35f4659dc8cec96d733a9c1ca6b74146a5d4ca6d
theorem h367_1 : d367.checked b367_1=true := by decide +kernel

def bad367 : List Nat := (b367_0 ++ b367_1)
theorem ok367 : d367.checked bad367=true :=
  (PointBits.Chart.checked_append _ h367_0 h367_1)

def codes370 : Array Nat := (wordBlock 7 60 0x328000032800000000000000000000000000000000000000000000000000000000000000000000000 ++
      wordBlock 7 4 0x0).toArray
def d370 : Chart :=
  let commands : Array Action := #[.empty, .directed (.high 2) (.low 2)]
  ⟨[.tip,.mark,.run,.mark,.mark,.mark],[2,14,49,14,14,14],(wordBlock 1 60 0x220000000000 ++
      wordBlock 1 4 0x0).toArray.map (fun i => commands[i]!)⟩

def b370_0 : List Nat := wordBlock 22 3 0x24c1909fc3deab219
theorem h370_0 : d370.checked b370_0=true := by decide +kernel

def bad370 : List Nat := b370_0
theorem ok370 : d370.checked bad370=true :=
  h370_0

def codes371 : Array Nat := (wordBlock 8 60 0x4300430043004300430043000fe10fe10fe10fe18700870087008700e100e100e100e100e100e100e100e100e100e100e100e1000000000000000000 ++
      wordBlock 8 4 0x43004300).toArray
def d371 : Chart :=
  let commands : Array Action := #[.empty, .directed .zero (.low 5), .directed (.high 2) (.low 2), .directed (.low 5) .zero, .directed (.high 1) (.low 1)]
  ⟨[.tip,.run,.run,.mark,.mark,.mark],[2,49,49,14,14,14],(wordBlock 3 60 0x820820820659659410410208208208208208208000000 ++
      wordBlock 3 4 0x820).toArray.map (fun i => commands[i]!)⟩

def b371_0 : List Nat := wordBlock 24 60 0xa22275a28faea2a8f2bf620269ad6468d89a6936d268f6ba68f70e68f754a436e5a49ce9a4f564a4b029a4b0fbc16f3dc1c4626b2cf96b78016c59196ae1f16ae2a77bbf817b2fbc7becad89977d8a49358a13aba6525bb55ecd6cde6d6d90256ec8516d5a9b6d5ae16d5c318cc9e28cd0d48cd41c8bb5f98c181b9b35ba9b5dd36f338070149870aaa86ee8786ee9047fd9f77f52de808a8b8000158001b9b97943ba6e337181cf71ccd77217df70ebbf70ec67 ++
      wordBlock 24 21 0x4aaddf3083945ef4247532f98494fd84a44d837acf9300d5a15d5da04ab3a13d5167eb3d68496366d89367c90167cb3167cbbd77352277935a7753428592c2
theorem h371_0 : d371.checked b371_0=true := by decide +kernel

def bad371 : List Nat := b371_0
theorem ok371 : d371.checked bad371=true :=
  h371_0

def codes373 : Array Nat := (wordBlock 8 60 0xe169000000000000e169000000000000e100000000000000e1000000e100e1000000e100e100e1000000e100e169e10000000000e169e10000000000 ++
      wordBlock 8 60 0xf008700000000000000000000000000000000006900690000000f006900690000000f000000870087008700000087008700870000000000 ++
      wordBlock 8 8 0xf008700).toArray
def d373 : Chart :=
  let commands : Array Action := #[.empty, .directed .zero (.low 6), .directed (.low 3) (.high 3), .directed (.high 3) (.low 3), .directed (.low 6) .zero]
  ⟨[.tip,.mark,.mark,.run,.mark,.mark,.mark],[2,14,14,49,14,14,14],(wordBlock 3 60 0x280000280000200000200208008208008288000288000 ++
      wordBlock 3 60 0x818000000000000410020410020018618018618000 ++
      wordBlock 3 8 0x818).toArray.map (fun i => commands[i]!)⟩

def b373_0 : List Nat := wordBlock 26 60 0x7dfb655f7339d7e061ee07e24f82b94ce24566f891690e245a898dd317630bf198c352323165da8c111be47f74391fef6e47fc2f96281fa4cea8693534ba4d57eb936830da121c96870995a0f6ce9ebee7a7a85b49ea16e67adb76a1ba92686ffbca66312e998c4ea6b0c9e9a82d7a910fd6a46edbadc87deba5ae5ae97226cdea29b372806c05c69b5e65e6d7997fb5fe7e6d7c461b73a9fadcf53bbbb7b7aef74b9bbdd62f006a9fc00d41ef9a38ec2b7f730ae324c42f3d721dfbac867dab172835 ++
      wordBlock 26 18 0x3f6464cfdbc7344d35b913582653cbb914f4454324934cc92eba3250a21b445e36e225edce84ec75167c1ed33787b4d711ed35ee8130b4df6b2f7
theorem h373_0 : d373.checked b373_0=true := by decide +kernel

def bad373 : List Nat := b373_0
theorem ok373 : d373.checked bad373=true :=
  h373_0

def codes375 : Array Nat := (wordBlock 8 60 0x2500250025002500000000000000000000000000000000000000000000000000e100e100e100e1000000000000000000 ++
      wordBlock 8 4 0x0).toArray
def d375 : Chart :=
  let commands : Array Action := #[.empty, .directed .zero (.low 5), .directed (.low 1) (.high 1)]
  ⟨[.tip,.run,.run,.mark,.mark,.mark],[2,49,49,14,14,14],(wordBlock 2 60 0x888800000000000044440000 ++
      wordBlock 2 4 0x0).toArray.map (fun i => commands[i]!)⟩

def b375_0 : List Nat := wordBlock 24 12 0x75c36f927c7fa14e12afaa95777a1986aebb943326c020db8a1c0fa6c2c8b51f50c38e29
theorem h375_0 : d375.checked b375_0=true := by decide +kernel

def bad375 : List Nat := b375_0
theorem ok375 : d375.checked bad375=true :=
  h375_0

def codes383 : Array Nat := (wordBlock 8 60 0xe100e10000000000e100e1000000000000000000000000000000000000000000 ++
      wordBlock 8 4 0x0).toArray
def d383 : Chart :=
  let commands : Array Action := #[.empty, .directed .zero (.low 5)]
  ⟨[.tip,.run,.mark,.run,.mark,.mark],[2,49,14,49,14,14],(wordBlock 1 60 0xa0a00000 ++
      wordBlock 1 4 0x0).toArray.map (fun i => commands[i]!)⟩

def b383_0 : List Nat := wordBlock 24 3 0xa590318cd07d80e40e
theorem h383_0 : d383.checked b383_0=true := by decide +kernel

def bad383 : List Nat := b383_0
theorem ok383 : d383.checked bad383=true :=
  h383_0

def codes385 : Array Nat := (wordBlock 8 60 0xe100e100e100e100e100e100e100e10000000000000000000000000000000000 ++
      wordBlock 8 4 0x0).toArray
def d385 : Chart :=
  let commands : Array Action := #[.empty, .directed .zero (.low 5)]
  ⟨[.tip,.mark,.run,.run,.mark,.mark],[2,14,49,49,14,14],(wordBlock 1 60 0xaaaa0000 ++
      wordBlock 1 4 0x0).toArray.map (fun i => commands[i]!)⟩

def b385_0 : List Nat := wordBlock 24 6 0x64d1f364f083653306b35b27bebb7cc78f8b
theorem h385_0 : d385.checked b385_0=true := by decide +kernel

def bad385 : List Nat := b385_0
theorem ok385 : d385.checked bad385=true :=
  h385_0

end Seven.GateBits.Sparsealpha1betaRevPlan2
