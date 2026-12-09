module

public import Draft.Core.GatePointBits
public import Draft.Core.GateChunkBits

@[expose] public section

/-! # Single-request tests for the signed exterior colours -/

namespace Seven.GateBits.Sparsebeta1betaPlan114

open GateTable PointBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def codes2314 : Array Nat := (wordBlock 8 60 0xc1e3c18700000000c1e3c187000000000000000000000000000000000000000000000000000000000000000000000000 ++
      wordBlock 8 60 0x0 ++
      wordBlock 8 8 0x0).toArray
def d2314 : Chart :=
  let commands : Array Action := #[.empty, .directed (.high 3) (.low 3), .directed .zero (.low 5), .directed (.low 1) (.low 6)]
  ⟨[.tip,.tip,.mark,.run,.mark,.mark,.mark],[2,14,14,49,14,14,14],(wordBlock 2 60 0xb900b9000000000000000000 ++
      wordBlock 2 60 0x0 ++
      wordBlock 2 8 0x0).toArray.map (fun i => commands[i]!)⟩

def b2314_0 : List Nat := wordBlock 26 60 0x689a4c9a253c06887871a1fdf1685c9f9a167c561dafb1854945612c9fd6c49735a38f4568042556099c9578fac556e0354e581e4df1ae12f87244bcf8f91ec9c5468e2c918f5b7462b3450041aa3fd87f8fc47643e76f40e127c338243f4dd7663374b5f4db53bc369d040c89e933222484c7f25b2a859e0a961b02a4db308b705b22bf2448a9b68229972c6caa131b27d686c567413764484d902c13615cc4d0ed80bc760c2efd580bafcac2e1dac04132081037100400e700fe37103d5d900f4cab ++
      wordBlock 26 40 0xb9f4c9ee074ceb278da2c1a3d4b0562fab0e445ab14f32ab1267aab1d46925e5aa45f4628e6414a2fd9427342439cab05e6f93139bd1ff66d706c9b23caa5ab91396a8e865a0d758f0cca23b7cca8ed479a1d8d0b8745c461cb6828720395fec6c37faf029fe70f477fd709dfaaac77e7fcddf29f2704e8cdc11a0870366adc038c6
theorem h2314_0 : d2314.checked b2314_0=true := by decide +kernel

def b2314_1 : List Nat := wordBlock 26 8 0xc6619b31763c5c5b3666fe648dbec0206fa1f3fba903cae9aac6
theorem h2314_1 : d2314.checked b2314_1=true := by decide +kernel

def bad2314 : List Nat := (b2314_0 ++ b2314_1)
theorem ok2314 : d2314.checked bad2314=true :=
  (PointBits.Chart.checked_append _ h2314_0 h2314_1)

def codes2316 : Array Nat := (wordBlock 8 60 0xe300000000000000e30000000d008700e30000000d00870000000000c100000000000000c1000000c100000000000000c1000000000000 ++
      wordBlock 8 60 0x690000008700000069000000870000000000000000000000000000000000000000000000000000000000000000000000e30000 ++
      wordBlock 8 8 0x0).toArray
def d2316 : Chart :=
  let commands : Array Action := #[.empty, .directed .zero (.low 5), .directed (.high 3) (.low 3), .directed (.low 5) .zero, .directed (.low 1) (.low 6), .directed (.low 3) (.high 3)]
  ⟨[.tip,.tip,.mark,.run,.mark,.mark,.mark],[2,14,14,49,14,14,14],(wordBlock 3 60 0x1000001000c21000c2000040000040040000040000 ++
      wordBlock 3 60 0x140080140080000000000000000000000000100 ++
      wordBlock 3 8 0x0).toArray.map (fun i => commands[i]!)⟩

def b2316_0 : List Nat := wordBlock 25 60 0xc00bc45b4a3e2d7bdf96bd1ceafd6c454d7c16a3477b4d801da51e0b528f0428f79654341159f4784cfa3bf67b0ee9377ddf9b9e65cdc9f2e59e17f1cbf9d8d56e6c5597922181af0e60058603984301caa139c5b09ce23822a76c09d7c1f472d0f795467a09423c69051e3481eeceb067559dd3aacec1cdba24b834d35c0fb0ace8bcd6583b6af88815778d6aba9da53bcb609c23804b755c25aff512b619894888049f74e191d4ccc8d4f46206bf3047cb97fe618bf61945e825e ++
      wordBlock 25 3 0x61b55030ca63186297a
theorem h2316_0 : d2316.checked b2316_0=true := by decide +kernel

def bad2316 : List Nat := b2316_0
theorem ok2316 : d2316.checked bad2316=true :=
  h2316_0

def codes2324 : Array Nat := (wordBlock 8 60 0xe3000000e3000000e3000000e3000000000000000000000000000000000000 ++
      wordBlock 8 4 0x0).toArray
def d2324 : Chart :=
  let commands : Array Action := #[.empty, .directed (.low 1) (.low 5)]
  ⟨[.tip,.tip,.run,.run,.mark,.mark],[2,14,49,49,14,14],(wordBlock 1 60 0x44440000 ++
      wordBlock 1 4 0x0).toArray.map (fun i => commands[i]!)⟩

def b2324_0 : List Nat := wordBlock 23 3 0x13f714a0c9cb39feac
theorem h2324_0 : d2324.checked b2324_0=true := by decide +kernel

def bad2324 : List Nat := b2324_0
theorem ok2324 : d2324.checked bad2324=true :=
  h2324_0

def codes2326 : Array Nat := (wordBlock 8 60 0xe30000c1e30000000000000000000000e300000000000000000000000000000000000000000000000000000000000000000000 ++
      wordBlock 8 60 0xa9000000000000000000000000000000000000000000000000000000000000000000000000000000000000c1e30000 ++
      wordBlock 8 8 0xa90000).toArray
def d2326 : Chart :=
  let commands : Array Action := #[.empty, .directed (.low 1) (.low 6), .directed .zero (.low 5), .directed (.high 4) (.low 4)]
  ⟨[.tip,.tip,.mark,.mark,.run,.mark,.mark],[2,14,14,14,49,14,14],(wordBlock 2 60 0x10900000100000000000000000 ++
      wordBlock 2 60 0x300000000000000000000090 ++
      wordBlock 2 8 0x30).toArray.map (fun i => commands[i]!)⟩

def b2326_0 : List Nat := wordBlock 26 21 0x2e01769b8047fead1673ab418d68c624aa315dd98574325a167fd5607c8520ecd9422b1a4bc19591e6ba3441b2350ccbeb3f01580f231963b71df4e162c8373ab7cdac48f
theorem h2326_0 : d2326.checked b2326_0=true := by decide +kernel

def bad2326 : List Nat := b2326_0
theorem ok2326 : d2326.checked bad2326=true :=
  h2326_0

def codes2332 : Array Nat := (wordBlock 8 60 0xe3000000e30000c1e300000000000000e3000000e300000000000000c1000000000000000000000000000000c100000000000000000000 ++
      wordBlock 8 60 0xa9000000000000000000000000000000a900000000000000000000000000000000000000000000000000000000000000000000c1e30000 ++
      wordBlock 8 8 0x0).toArray
def d2332 : Chart :=
  let commands : Array Action := #[.empty, .directed .zero (.low 5), .directed (.low 1) (.low 6), .directed (.high 4) (.low 4)]
  ⟨[.tip,.tip,.mark,.mark,.run,.mark,.mark],[2,14,14,14,49,14,14],(wordBlock 2 60 0x2020600020200010000000100000 ++
      wordBlock 2 60 0x3000000030000000000000000060 ++
      wordBlock 2 8 0x0).toArray.map (fun i => commands[i]!)⟩

def b2332_0 : List Nat := wordBlock 26 42 0xb9f627eb063b3a3636298ed533622b62d8285e360929297c5e3b5bf4d356dc61559644d563ed8158e0ff54dcc9c535ae3548d76150ba43942abb84f796113ae51e4c28c192a7b5e49983b92633114698eb91a304b437032d0da24a425dbad0410bb3e7c538f954523cc3538f2ac373c41ed8e79994383fd64e0f9fd37324fcdcb92b36cbb48db241a
theorem h2332_0 : d2332.checked b2332_0=true := by decide +kernel

def bad2332 : List Nat := b2332_0
theorem ok2332 : d2332.checked bad2332=true :=
  h2332_0

def codes2334 : Array Nat := (wordBlock 8 60 0xc1e3c1e300000000000d000000000000c1e3c1e300000000000d00000000000000c1000000000000c1c100000000000000c1000000000000c1c1 ++
      wordBlock 8 60 0xc1a90000000000e300a9000000000000c1a90000000000e3000000000000000000000000000000000000000000000000000000000000000000000000 ++
      wordBlock 8 8 0xa9000000000000).toArray
def d2334 : Chart :=
  let commands : Array Action := #[.directed .zero (.low 5), .empty, .directed (.low 5) .zero, .directed (.low 1) (.low 6), .directed (.high 4) (.low 4)]
  ⟨[.tip,.tip,.mark,.mark,.run,.mark,.mark],[2,14,14,14,49,14,14],(wordBlock 3 60 0x2430c924a2492430c924a249248249240249248249240 ++
      wordBlock 3 60 0x10924b30924910924b249249249249249249249249249 ++
      wordBlock 3 8 0x309249).toArray.map (fun i => commands[i]!)⟩

def b2334_0 : List Nat := wordBlock 25 60 0x971505478aa2e3bf4bb1bede38dd985c66a0922c7a1113b8ff89bf13c46af1a22e1dd01717680a0a43f55c11fa4dacfb4c1d7d708bbe44109efbc04f522207a78f9381c67db90a20da0e5d5d594d2eac09174cc14ba3fc25caf552e4e0e171ddc4b2dd415652c1272955137ce069bc12b4de05da6c9e6d35bd169a46834d1269a40d758ff92a47bed143df687182ca24bc531a5dde3f2eee7e976dad4ba3f365cfb212e5932959568080d0b23e7cbe1f3e5a09fed8c3e828a1f4139 ++
      wordBlock 25 40 0xc992ef64c071b25bb5d929084c76a99e331feb14fe5588ad88c34ea2e1989b709838d8456c0c226b05d15d06dfa69d6dc615b61191daee076d3574768066db3fa07d9f58feaac00d55252ea9f096d45dd1ea218834f6a0ea77f845357076969f394ae4969d728f4e2a8266d924f3698f999581d4c28c065cc9c52e605c
theorem h2334_0 : d2334.checked b2334_0=true := by decide +kernel

def b2334_1 : List Nat := wordBlock 26 54 0xc80e2371e2b54c70b66b1a10e2c60437718009fc5814c315ffc6c1655070181bebfdd216fd668dbf5848efb5a13be511b6f93999b9b4e7ae6c360b8aeac6e2b547b82b5e2e0a80eb7a6876dc9306b723672cc231eb28358ec80727b1ff14ec3ee3ab078406bfd87aaff20f2af688babd76dead617bab544f6ab5694a94b25ea51c59a8c7d7aa30f20a4abdda92a4a2a3a54128e8a30a323e1e8c8a1da29ce72866020a19553271d4f99b70c426bbccd
theorem h2334_1 : d2334.checked b2334_1=true := by decide +kernel

def bad2334 : List Nat := (b2334_0 ++ b2334_1)
theorem ok2334 : d2334.checked bad2334=true :=
  (PointBits.Chart.checked_append _ h2334_0 h2334_1)

def codes2340 : Array Nat := (wordBlock 8 60 0xe3000000e3000000e3000000c1000000c1000000c1000000c1000000e3000000e3000000e3000000e3000000000000000000000000000000000000 ++
      wordBlock 8 4 0xe30000).toArray
def d2340 : Chart :=
  let commands : Array Action := #[.empty, .directed (.low 1) (.low 5), .directed .zero (.low 4)]
  ⟨[.tip,.tip,.run,.run,.mark,.mark],[2,14,49,49,14,14],(wordBlock 2 60 0x101010202020201010101000000000 ++
      wordBlock 2 4 0x10).toArray.map (fun i => commands[i]!)⟩

def b2340_0 : List Nat := wordBlock 23 18 0x31bff860376fbebd696b6b16d0bffd90927a621f3476bb688115ce7bbd98fc79274faa32b98c54ffb854b5301a171f10dd3c501c
theorem h2340_0 : d2340.checked b2340_0=true := by decide +kernel

def bad2340 : List Nat := b2340_0
theorem ok2340 : d2340.checked bad2340=true :=
  h2340_0

def codes2354 : Array Nat := (wordBlock 7 60 0x1940000194000000000000000000194000019400000000000000000000000000000000000000000000000000000000000 ++
      wordBlock 7 4 0x0).toArray
def d2354 : Chart :=
  let commands : Array Action := #[.empty, .directed (.high 2) (.low 2)]
  ⟨[.tip,.tip,.run,.mark,.run,.mark],[2,14,49,14,49,14],(wordBlock 1 60 0x44004400000000 ++
      wordBlock 1 4 0x0).toArray.map (fun i => commands[i]!)⟩

def b2354_0 : List Nat := wordBlock 23 3 0x177561ab8845c89006
theorem h2354_0 : d2354.checked b2354_0=true := by decide +kernel

def bad2354 : List Nat := b2354_0
theorem ok2354 : d2354.checked bad2354=true :=
  h2354_0

def codes2356 : Array Nat := (wordBlock 8 60 0x8700000000000000870000000000000087000000000000008700000000000000870087000000000087008700000000008700870000000000870087 ++
      wordBlock 8 4 0x0).toArray
def d2356 : Chart :=
  let commands : Array Action := #[.directed (.high 3) (.low 3), .empty]
  ⟨[.tip,.tip,.mark,.run,.run,.mark],[2,14,14,49,49,14],(wordBlock 1 60 0xbfbfbfbfafafafa ++
      wordBlock 1 4 0xf).toArray.map (fun i => commands[i]!)⟩

def b2356_0 : List Nat := wordBlock 23 21 0x5e6ddabbdcd777b9a2ef7315dee5eb082755cfe86b9fd0573f95ae7f292792ea4f25c49e4b093c95d218e4d614fe25fd5a3a9bf6587ed8839490842aa
theorem h2356_0 : d2356.checked b2356_0=true := by decide +kernel

def bad2356 : List Nat := b2356_0
theorem ok2356 : d2356.checked bad2356=true :=
  h2356_0

end Seven.GateBits.Sparsebeta1betaPlan114
