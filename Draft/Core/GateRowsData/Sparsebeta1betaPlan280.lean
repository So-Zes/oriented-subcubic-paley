module

public import Draft.Core.GatePointBits
public import Draft.Core.GateChunkBits

@[expose] public section

/-! # Single-request tests for the signed exterior colours -/

namespace Seven.GateBits.Sparsebeta1betaPlan280

open GateTable PointBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def codes4396 : Array Nat := (wordBlock 8 60 0xe3e30000e3e30000e3e30000e3e30000e3e30000e3e30000e3e30000e3e30000e3e30000e3e30000e3e30000e3e30000e3e30000e3e30000e3e30000 ++
      wordBlock 8 4 0xe3e30000).toArray
def d4396 : Chart :=
  let commands : Array Action := #[.empty, .directed (.low 1) (.low 5)]
  ⟨[.tip,.tip,.mark,.mark,.run,.run],[2,14,14,14,49,49],(wordBlock 1 60 0xccccccccccccccc ++
      wordBlock 1 4 0xc).toArray.map (fun i => commands[i]!)⟩

def b4396_0 : List Nat := wordBlock 24 60 0x61d914617b2e6152c56140036123e060f4fb6073f960714b5f6c065f45ef5bd8af5bd0745b480e5b194c5ace1a5a44d15a1f4d59e70759cae459c24758c22d58be2856b7a353a3c8539103528d495113425068e85060de4dec9d4dd08f4d7c034bf0794be9644bdde84bd4874ba5a24b6d5c4ad77d495bee495a9748dca546c3e444c012428e1a41ac3e419cbd4173343f1dcd3e74f53c76e23bfd883bed7439fcc137ea2636e7ee36622532b1f132a116329350 ++
      wordBlock 24 40 0xac444bab9738aac4aba831a8a7d3dea77c96a74db1a6793ba65d18a65a6aa65a39a63d53a5c365a5c086a4e95fa48571a395efa18bd6a11b4aa017bea016fa9f45949f0d4e9ec33b9ea9fb9e94569e93929e92ff9dbb1c9d8c379d3ab29d1e8f9c30849bf83e991caf9819a997937261fc8c61f7c361e26e
theorem h4396_0 : d4396.checked b4396_0=true := by decide +kernel

def b4396_1 : List Nat := wordBlock 24 26 0xc7494bc74562c65a27c30e0dc1a25ac1a0fcbfcbddbccacbbaa352ba0b69b8e990b5da83b5adbbb5a23db59dd6b59ce1b573ebb53ba5b4b9dfb4b421b44b6eb42f4bb2c521b2c265b26c52aced7c
theorem h4396_1 : d4396.checked b4396_1=true := by decide +kernel

def bad4396 : List Nat := (b4396_0 ++ b4396_1)
theorem ok4396 : d4396.checked bad4396=true :=
  (PointBits.Chart.checked_append _ h4396_0 h4396_1)

def codes4406 : Array Nat := (wordBlock 8 60 0xe3e30000e3000000e3000000e3e30000e3e300000000000000000000e3e30000e3e30000e3000000e3000000e3e30000e3e300000000000000000000 ++
      wordBlock 8 4 0xe3e30000).toArray
def d4406 : Chart :=
  let commands : Array Action := #[.empty, .directed (.low 1) (.low 5)]
  ⟨[.tip,.tip,.run,.mark,.mark,.run],[2,14,49,14,14,49],(wordBlock 1 60 0xc88cc00cc88cc00 ++
      wordBlock 1 4 0xc).toArray.map (fun i => commands[i]!)⟩

def b4406_0 : List Nat := wordBlock 24 48 0xc73f45c6b357c63d71c5320dc4a61fc3299dc31989c14059bf0f26be2c85bd2f79bd0f51bc28ddbbfb52ba8a0eb856c1b64989b5207ab4c3c1b333f9b22d5db12876b10daaaf1b3eaed2e3adcc47aa1a87a9ec43a94238a7a498a69dfca3a8c0a255faa10a78a065509f422636cb6c36ca7736c79836c1da349bbd349a97348f1b348c3c33fecb33fdd633fbec33f62e
theorem h4406_0 : d4406.checked b4406_0=true := by decide +kernel

def bad4406 : List Nat := b4406_0
theorem ok4406 : d4406.checked bad4406=true :=
  h4406_0

def codes4408 : Array Nat := (wordBlock 8 60 0xe3e30000e3e30000e3e30000e300000000e38700e300000000e38700e3e30000e3e30000e3e30000e3e30000e300000000e38700e300000000e38700 ++
      wordBlock 8 4 0xe3e30000).toArray
def d4408 : Chart :=
  let commands : Array Action := #[.empty, .directed (.high 3) (.low 3), .directed (.low 1) (.low 5)]
  ⟨[.tip,.tip,.mark,.run,.mark,.run],[2,14,14,49,14,49],(wordBlock 2 60 0xa0a0a080248024a0a0a0a080248024 ++
      wordBlock 2 4 0xa0).toArray.map (fun i => commands[i]!)⟩

def b4408_0 : List Nat := wordBlock 24 60 0xa8d7d1a698f4a698a0a69718a6964da69153a690b2a690a4a63b9aa63390a1fb42a1f894a1f39aa1deeea1ce729efd0d9efcc09efa439ef9da9ef9d39ef49a9ef4709e89a29e8446909d1989d7377c5dfd6186705ef5ea5ad865594e7b55ba605546315543835540d55538cb4d7d9f4a69cb47a7dc47a52e479d244797c845cc063fa9233eca263ec21c3ebcc03eba12395ed138b2bd37df3a32c5a532b007329d143297b73284c43279d932772e3266e6325ede ++
      wordBlock 24 24 0xc72758c5c28fc19276beca3bb79b5fb798e2b79355b7864eb74ce5b5dca0b5dc61b5d116b5d0fab5d0deb5ceedb5ce45b598deb59630b2d2eeb054f5a93780a909c6a8fe7ba8fc60
theorem h4408_0 : d4408.checked b4408_0=true := by decide +kernel

def bad4408 : List Nat := b4408_0
theorem ok4408 : d4408.checked bad4408=true :=
  h4408_0

def codes4412 : Array Nat := (wordBlock 8 60 0xe300000000e3000000e3000000000000000000000000000000000000e3000000e300000000e3000000e3000000000000000000000000000000000000 ++
      wordBlock 8 4 0xe3000000).toArray
def d4412 : Chart :=
  let commands : Array Action := #[.empty, .directed (.low 1) (.low 5)]
  ⟨[.tip,.tip,.run,.mark,.mark,.run],[2,14,49,14,14,49],(wordBlock 1 60 0x844000088440000 ++
      wordBlock 1 4 0x8).toArray.map (fun i => commands[i]!)⟩

def b4412_0 : List Nat := wordBlock 24 9 0xc52efdc13a39b6e26ab22274aafc27a48e894f04e440a50f397f31
theorem h4412_0 : d4412.checked b4412_0=true := by decide +kernel

def bad4412 : List Nat := b4412_0
theorem ok4412 : d4412.checked bad4412=true :=
  h4412_0

def codes4414 : Array Nat := (wordBlock 8 60 0xe3e3000000e3ed00e3000000e3e30000e3e3000000000000e3e30000000000000000000000000000e3e3edede3e30000e3e3000000000000e3000000 ++
      wordBlock 8 60 0xe3ed00e3000000e3e30000e3e3000000000000e3e30000000000000000000000000000e3e3edede3e30000e3e3000000000000e3000000e3e30000 ++
      wordBlock 8 8 0xe3e30000e3e30000).toArray
def d4414 : Chart :=
  let commands : Array Action := #[.empty, .directed (.low 1) (.low 6), .directed (.high 6) (.low 6)]
  ⟨[.tip,.tip,.mark,.mark,.mark,.mark,.run],[2,14,14,14,14,14,49],(wordBlock 2 60 0x501840505000500000005a50500040 ++
      wordBlock 2 60 0x1840505000500000005a5050004050 ++
      wordBlock 2 8 0x5050).toArray.map (fun i => commands[i]!)⟩

def b4414_0 : List Nat := wordBlock 26 60 0x44296bd0e95c943a528d0e93ae43a4df50e4a904334da10a9aee41828e5049e8d4122b4904427840e9489038a5640d7995035e503fdc97cf411893d043d8f410633d03f40f3ec983c8a9a0f191793bf31c0ee0ffe3b7875ce763e039cd948e6f10839b4380e6cdc239b367ce1946d383f664e0d7e4374a4e4dd0384372e068db3f0936c6550dacdea32c6420cafe3c32bba34cade7932b24e8caaddb32ab520caaafb32a2b4cca83bc3298a7cca61aa3298154ca3db0328f228ace2612428a40570808 ++
      wordBlock 26 40 0x97676fe14157c7694a09bd711a66add5d96748065382118553e860f720581c7bd6071ee980be625a4409167294958bfa7162fe9b57f947d57b3465285f7547bcbe5103471439cf250e6ff5439b6a50e6c21422568507f4214018334f748853d416d4f47b213cfbf24f1fee53c7fb24bdc2712daef84b28ccd256c5e495b165181444
theorem h4414_0 : d4414.checked b4414_0=true := by decide +kernel

def b4414_1 : List Nat := wordBlock 26 60 0xa56a1c6939b32a463982918dfaa3e030a8d738aa2e19ea8b83cca2dd99a8b6652a25646a879a93a1d2f8a874b4fa14faaa833172a07584681c5fda0490ea8043229fc5c0a7d0a309f4272a7c993e9ef85367b8ff89ee352a7b8a9c9ee15027b7d369edd4b27b6fd09edb48a7b4b439ed28767afc929ebedc27aac329eaa6127a9c1e9ea3a267a8c0a9e90fbe7a43eb9e903fa78ef5a9a2f15266d1c499408ba64644298f35ba63a7b998bf276609ce497fe43a5fd35997e1fbe5e69979783b7a5de929 ++
      wordBlock 26 40 0xab11cfeac39d9aa8b59aaa2ca1aa07da6a61231a9283f6a404f9a900f4ea1f7c1a7faa269dde16a7775469cfc39a6f40669ac422a6b05d29abec6a6ae5aa9ab40ea6ac5829aa956a6a8fea9a8464a697b969a5df0a670b8699c1eda6560c299582fa65495698fc96a63dcea98ef30a639b2298e1caa5ffa6e97de73a5ed6a696fa15
theorem h4414_1 : d4414.checked b4414_1=true := by decide +kernel

def b4414_2 : List Nat := wordBlock 26 60 0xb76a232dd7727b75d8cadb69efb6572ded82debb609786d82333b608216d8187bb605736d8131fb602c56d7cbe9b5e0392d77efab5d3dfed74eeeb5adb0ed6ac0bb5a778ad69bf7b5a4fb6d679ecb59e7aad66e67b55091ed3a168b4e1a72d3350fb4b120ed1280ab449f5ed06c43b3c6a7ebb51feaead29ebaa741aea575eb9dad6addff9eb7752fadd946eb75d11adc5f32b67b04ad6bcc2b5af22ad66b86b497e9ad25d5ab496c3ad258c2b491c9ad1c686b3b60dac15126ae4711ab15296ac4f49 ++
      wordBlock 26 40 0xc33dd0f0cc7cbc32b3ff0c3c73c2c2a570aafa8c2a9e7b0a98e3c28a5f6f4aa85bd2a642f4a8fdbd2a26ef42427bd0504ef332fbbc33cfef006aabbfda5aefed32bbc343eee6c4abb99bbaee5ee4bb945faee2ed8bb77f32ed8d4cbb63516ed7066ba71aaae9c677b9ee4fee5ac07b8e7b3ee19197b7e9cd6df9c7db7e31a6df845f
theorem h4414_2 : d4414.checked b4414_2=true := by decide +kernel

def b4414_3 : List Nat := wordBlock 26 12 0xc4675af119abdc46355f117d43c43cacb10c11cc40751f101d2bc40186f0cf869c33e0e30cf774
theorem h4414_3 : d4414.checked b4414_3=true := by decide +kernel

def bad4414 : List Nat := ((b4414_0 ++ b4414_1) ++ (b4414_2 ++ b4414_3))
theorem ok4414 : d4414.checked bad4414=true :=
  (PointBits.Chart.checked_append _ (PointBits.Chart.checked_append _ h4414_0 h4414_1) (PointBits.Chart.checked_append _ h4414_2 h4414_3))

def codes4416 : Array Nat := (wordBlock 8 60 0xe3e30000e3e30000e3e3000000000000000000000000000000000000e3e30000e3e30000e3e30000e3e3000000000000000000000000000000000000 ++
      wordBlock 8 4 0xe3e30000).toArray
def d4416 : Chart :=
  let commands : Array Action := #[.empty, .directed (.low 1) (.low 5)]
  ⟨[.tip,.tip,.run,.mark,.mark,.run],[2,14,49,14,14,49],(wordBlock 1 60 0xccc0000cccc0000 ++
      wordBlock 1 4 0xc).toArray.map (fun i => commands[i]!)⟩

def b4416_0 : List Nat := wordBlock 24 48 0xc3cdd8bd82beba799bba11daba090fba0474b94b2cb0ede8abad3aa92740a8796fa86baca8695ba3d05fa3c020a3b593a39a9ca13dbe60c1df609c5b5dae9e5cfa775caf6f56d3f555cc90509dbb4f55164d94984d240c4803f54511fa4408e540cdd03ec83e3bab9a3a0cd336eb6336d09736c672367b6a352e5b350e333499403473bc345086342db034054d336f3d
theorem h4416_0 : d4416.checked b4416_0=true := by decide +kernel

def bad4416 : List Nat := b4416_0
theorem ok4416 : d4416.checked bad4416=true :=
  h4416_0

def codes4420 : Array Nat := (wordBlock 8 60 0xe3e3000000000000e3e300000000000000000000000000000000000000000000e3e3000000000000e3e3000000000000000000000000000000000000 ++
      wordBlock 8 4 0x0).toArray
def d4420 : Chart :=
  let commands : Array Action := #[.empty, .directed (.low 1) (.low 5)]
  ⟨[.tip,.tip,.mark,.run,.mark,.run],[2,14,14,49,14,49],(wordBlock 1 60 0xc0c00000c0c0000 ++
      wordBlock 1 4 0x0).toArray.map (fun i => commands[i]!)⟩

def b4420_0 : List Nat := wordBlock 24 6 0xc278c1bbe083aeb00e4f7d2a40eb3b39d9de
theorem h4420_0 : d4420.checked b4420_0=true := by decide +kernel

def bad4420 : List Nat := b4420_0
theorem ok4420 : d4420.checked bad4420=true :=
  h4420_0

def codes4422 : Array Nat := (wordBlock 8 60 0xe3e30000e3e30000e3e30000e300000000000000e300000000000000e3e30000e3e30000e3e30000e3e30000e300000000000000e300000000000000 ++
      wordBlock 8 4 0xe3e30000).toArray
def d4422 : Chart :=
  let commands : Array Action := #[.empty, .directed (.low 1) (.low 5)]
  ⟨[.tip,.tip,.mark,.run,.mark,.run],[2,14,14,49,14,49],(wordBlock 1 60 0xccc8080cccc8080 ++
      wordBlock 1 4 0xc).toArray.map (fun i => commands[i]!)⟩

def b4422_0 : List Nat := wordBlock 24 48 0xc81d19c58c00c58bf2c2fc0dbffaf6be6fe6be6fcabce722b78dc5b77b03b76841b7557fb742bdb72ffbb71d39b603dbb34dcbb03902b038fbad2623a9312fa91e6da90baba8f8e9a8e627a8d365a8c0a3a66863a202e4a1f022a1dd60a1ca9ea1b7dca1a51aa192589edc4e6201545d63895be23f563dcb4bf8e147de6e38223b3740ef36d0f8325673325393324dd3
theorem h4422_0 : d4422.checked b4422_0=true := by decide +kernel

def bad4422 : List Nat := b4422_0
theorem ok4422 : d4422.checked bad4422=true :=
  h4422_0

def codes4432 : Array Nat := (wordBlock 8 60 0xe3e30000e3000000e3000000e3e30000e3e30000e3000000e3000000e3e30000e3e30000e3000000e3000000e3e30000e3e30000e3000000e3000000 ++
      wordBlock 8 4 0xe3e30000).toArray
def d4432 : Chart :=
  let commands : Array Action := #[.empty, .directed (.low 1) (.low 5)]
  ⟨[.tip,.tip,.mark,.mark,.run,.run],[2,14,14,14,49,49],(wordBlock 1 60 0xc88cc88cc88cc88 ++
      wordBlock 1 4 0xc).toArray.map (fun i => commands[i]!)⟩

def b4432_0 : List Nat := wordBlock 24 60 0x9edbbf9edb8e9edb5d9edb2c9edafb9eb3f19ea9399ea5499e93c9994494994401993bf7984570982e47982d5297ca2997a31d97a1f761cda65f3d205dcb525da59d5da53b5b393c59af52568a165680e656805355978a5596f75470645467345466a1520ec1520e5f4dc5674ab19348493e48370f4836de47cbd847cae347384547129047122e441b0f441ade4076b540632f4062fe3ef4733ef4423b71c83b71043949c338d50037b33432abf33298d7328f2d ++
      wordBlock 24 40 0xadd792ad1de9ad1d87a9359ba9358da92b14a92a81a92277a8d7d1a7b53fa7b4aca77cc8a6a9daa6a9a9a6a978a6a947a6a916a6a8e5a6a8b4a65aa0a64fe8a63bc8a63a78a5fbb0a5faeca5c36aa20dd3a20dcca20441a1ed18a1ec23a19d47a0758ea0752ca017c49f61ec9f60f79f45059edc219edbf0
theorem h4432_0 : d4432.checked b4432_0=true := by decide +kernel

def b4432_1 : List Nat := wordBlock 24 44 0xc77416c46042c32d40c32c7cc2c48ec2c3cac2c367c2a868c1bcc4bd07dabd07a9bc3676bc3645bc3428bbfe31bb951cb79729b77bcab77baeb7701db76ef7b74384b603acb6037bb6034ab60319b602e8b602b7b60286b5d2deb5aa9eb5a7feb59d46b4e8c7b4e896b4b9e2b47b19b479f3b44bd2b2f89eaed9fdaed99baed561aeab13
theorem h4432_1 : d4432.checked b4432_1=true := by decide +kernel

def bad4432 : List Nat := (b4432_0 ++ b4432_1)
theorem ok4432 : d4432.checked bad4432=true :=
  (PointBits.Chart.checked_append _ h4432_0 h4432_1)

end Seven.GateBits.Sparsebeta1betaPlan280
