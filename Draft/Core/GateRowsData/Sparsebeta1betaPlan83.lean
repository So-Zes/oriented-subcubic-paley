module

public import Draft.Core.GatePointBits
public import Draft.Core.GateChunkBits

@[expose] public section

/-! # Single-request tests for the signed exterior colours -/

namespace Seven.GateBits.Sparsebeta1betaPlan83

open GateTable PointBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def codes1188 : Array Nat := (wordBlock 8 60 0xe3000900e3000900e3000981e3c10981e3c10981e3c10981e3c1090000000000000000000000000000000081e3000081e3000081e3000081e30000 ++
      wordBlock 8 4 0xe30009).toArray
def d1188 : Chart :=
  let commands : Array Action := #[.empty, .directed (.low 1) (.low 5), .directed .zero (.high 3), .directed (.high 3) .zero, .directed .zero (.low 4)]
  ⟨[.tip,.tip,.run,.run,.mark,.mark],[2,14,49,49,14,14],(wordBlock 3 60 0x43043043463463463463000000000000440440440440 ++
      wordBlock 3 4 0x43).toArray.map (fun i => commands[i]!)⟩

def b1188_0 : List Nat := wordBlock 21 60 0x730f7b7e821bf100db0866d71d365641b2998d84c56c19eb5c031ade90becd05f5a42f1d3178b88af248578c22a59d9529dc9e89b4f389a1c5cd0dfd67fff93fff59fff74fff827ffa53ffcb9ffdb4ffea27db633eced9db7a0eda4876ad73b4a79d1194e877a70fc8387821bc514ddf7a6c4c0361fe17aaa4bd2425aa312d3f2955264aa6223fbf41fd980e73e47355a377751ba9483dca8182d207bcd ++
      wordBlock 21 40 0xb2619d8ebe6c746b529d5a93c4d2cc369630b42dc7a1681cf60be7abc73d1f59e836ceeec2772c9386ed9c2b2ca943e543ff0bd5b85d25c173520b510fa1407cf7a3b4cc5da60eed2f976975bb4b05da566ed2a57693dbac3a5d6046eaf6175689ba2a7dd0f1ee627b
theorem h1188_0 : d1188.checked b1188_0=true := by decide +kernel

def b1188_1 : List Nat := wordBlock 22 60 0x7856b1da59e769641da582769599da53c769449da4f67693a1d5eb47571a1d5adc756861d0fd4743c41cc486730f41c9c1b72665dc990b71da5dc741371cfddc738771cdadc5444714e01c28d8702e1dc09ff6e60c9ae86e6b9b99a76e566211d985376501c193fac63cbfd8f1776120c58476d60e75183910604f497f1175fbe3d7a60f5e921d763115ccce1732c85cca79732745cc92970d365c33896e7b25b9d796c1be ++
      wordBlock 22 40 0x9e0786781399d3b1674bb59c9ed6726f19b838e5af5d95221e5463b95063653e7d9469f6519b993d3e64f4359379f6441eb90fe7e234b888c9b2219c28863fa1754c85d22207d1281f13a0728881c0f201ef98078d5ffbc07fe8e1fdc787f68b1f88e97e2095f185d7c5e65e1670
theorem h1188_1 : d1188.checked b1188_1=true := by decide +kernel

def b1188_2 : List Nat := wordBlock 23 60 0x61654ac2c9ed85913b0b1ef60e670c1c6c18139a2fdeae5fb8c4bdb2717b58a2f5edf5ebaaebd22797a3292efb145cfa0cb9e7d970cfe2e19b65b9de8b73ab96cc982d836e5abec8b57a116af182d5dea5abbb8b24a515c8b0ab446f5685ceaac33555804aa8561531ff2a639c54adfea958ed529006a51cfd4770da8c33151860ea275d542ab0a852dd50a52ea149b542928a82d215059ee9fcd353f936a7f25f4fe38a9fc6dd3e669a782c1 ++
      wordBlock 23 40 0x9795392f27625da13cb92aa9723cd2cd246599e6cb1155961f9b2c3c2658722c8c5d28f1eb71e3a5e2ff0345fc7e880f911012e201dccc03ad57d9f6cfb38b9eb7cdbd6c8b666068cc561d95d2032048f640796c78b818f04a3179d462f098c48bf187ef9b0fd8361fa5ec395298717f30b2eb
theorem h1188_2 : d1188.checked b1188_2=true := by decide +kernel

def b1188_3 : List Nat := wordBlock 23 60 0xd0e92fa1cc3f4354ae869d1cf72079eddef3d84367af01cf5c7b9eb5db3ca82e792b9ce53579ca39f32f71665bd2cc47a5987ffb2565564a8d6c94d6b9291a724d96e49a69c895739124c72129c6423b0c7ef018f6edf1ed17e3d96bc7b14f8ebfd71d736e0c1a7c1803f786b76e7c3c5cf62cb871296ff1aadfdd35bfae2b7f12d6f5586de98adba6d7b749176e2962dc40656a6fdab8cb1571652a52c8d4a409a4c8b549852a697abcd2e93 ++
      wordBlock 23 40 0xe0bff1c176b37f989eff0c7df34c1be5d436eb53edd5e3dae351b5bd7366d06ecd885d9286fb247af5ec51ebd657d689bdad042b59a736b31d6d5a8a5ab4e3f56965ead07ed588b5ab052b55705eaad47d551b3aa9a374e679e9cc2fd38f83a718ef4e2bae9c4b3d3416fa67cbf4b898e9706d
theorem h1188_3 : d1188.checked b1188_3=true := by decide +kernel

def b1188_4 : List Nat := wordBlock 24 60 0x8232428154fe81512a813b0381366b81157f8110e781000180b35580684d80592b8056df7e51257e50617d45577d430b7cb4757cb3b17c597a7c55a67c41bd7c3ebb7c3c6f7c19f77c155f7bc36a7bbf967bbb0c7b52de7b4f0a7b381f7b35d379a0a7799fe37723a5771fd1752a707529ac75067575036574e96a74e7e274df6874dea4747f9b747ed77423d4742310740a9f74060773748f736ff773040372ff6b70a0fc709dec70857c70833070652a706466 ++
      wordBlock 24 40 0x8cdd278cae6f8caa9b8c869d8c84518c7c0f8c55b98c30358c16118c13c58ba7d38ba3ff8a913f8a8e2f8a46358a43258a2b7d8a26e5899a9b8996c78986dd876064875edc85cb3785c763857f66857ea2844c90844b08842e8b842ab7841e93841b8383bdff83ba2b836236835e62826660826414823616
theorem h1188_4 : d1188.checked b1188_4=true := by decide +kernel

def b1188_5 : List Nat := wordBlock 24 60 0xa745b6a64db4a64b68a2393da23569a01c0da018fda0014b9ffeff9ffd779ffcb39fd1019fcdf19fb6499fb1b19f20379f1b9f9b0af49b072098ec3998eb7597f12997eedd95d86a95d7a695ab4b958e25958a5195431d953f49953da595153b94d1ce94d10a94b64b94b4c394257094232493d5ce93cb3293ca6e927a5192767d9218389215ec91f2b491f06891e75491bdfa91bd3690c16090bfd88db50b8db1378d3f518d3ab98d1cad8d1a618cf4498cefb1 ++
      wordBlock 24 31 0xc39cd8c39a8cbcf918bcf854b89d9fb89c17b833cdb83309b83245b82ff9b80cc4b80a78b7c1bbb7bf6fb5a54fb5a48bb4a8b5b4a72db0e0cfb0dcfba966baa965f6a805e1a8051da802d1a80149a7ca0da7c949a76f12a76b3ea7498a
theorem h1188_5 : d1188.checked b1188_5=true := by decide +kernel

def bad1188 : List Nat := ((b1188_0 ++ (b1188_1 ++ b1188_2)) ++ (b1188_3 ++ (b1188_4 ++ b1188_5)))
theorem ok1188 : d1188.checked bad1188=true :=
  (PointBits.Chart.checked_append _ (PointBits.Chart.checked_append _ h1188_0 (PointBits.Chart.checked_append _ h1188_1 h1188_2)) (PointBits.Chart.checked_append _ h1188_3 (PointBits.Chart.checked_append _ h1188_4 h1188_5)))

def codes1220 : Array Nat := (wordBlock 8 60 0xc1000000c100c165c100c165c1000000c1000000c100c165c100c165c100c100c100c100c100c1e3c100c1e3c100c100c100c100c100c1e3c100c1e3 ++
      wordBlock 8 4 0xc1000000).toArray
def d1220 : Chart :=
  let commands : Array Action := #[.directed (.low 1) (.low 5), .directed .zero (.low 4), .empty, .directed (.high 2) (.low 2)]
  ⟨[.tip,.tip,.run,.mark,.run,.mark],[2,14,49,14,49,14],(wordBlock 2 60 0x6a67676a6a67676666646466666464 ++
      wordBlock 2 4 0x6a).toArray.map (fun i => commands[i]!)⟩

def b1220_0 : List Nat := wordBlock 24 60 0xc8518fc82c0bc0d586c0b002c08a7ec064fac03f76c019f2c00c8cc00482bfff26bfff1cbff46eb6f671b0664cb040c8b01b44aff5c0afd03cafc832afc028afc022afb81eafaab8af8534aa81baa4caa99d9c639c252e9a3d609574dc930f1d8f3fdd8bc35e869a6283f71b8196e880a85f7f6c2279b50f7448ff730f577008e26f27c86c4f0a6bb3a56b48756b3ae56aad0c6a84cc69d3f068779368271367f17b2f8ba72592651dce1617c72e128795094525 ++
      wordBlock 24 9 0xc90d23c8e79fc8c21bc8b207c8a4a1c8a1f3c8a1e7c89c97c87713
theorem h1220_0 : d1220.checked b1220_0=true := by decide +kernel

def bad1220 : List Nat := b1220_0
theorem ok1220 : d1220.checked bad1220=true :=
  h1220_0

def codes1222 : Array Nat := (wordBlock 8 60 0xc100c100c100c100c100c100c100c100c100c100c100c100c100c100c1000000c100c100c1000000c100c100c1000000c100c100c1000000c100c100 ++
      wordBlock 8 4 0xc100c100).toArray
def d1222 : Chart :=
  let commands : Array Action := #[.empty, .directed .zero (.low 4)]
  ⟨[.tip,.tip,.mark,.run,.run,.mark],[2,14,14,49,49,14],(wordBlock 1 60 0xaaaaaaa8a8a8a8a ++
      wordBlock 1 4 0xa).toArray.map (fun i => commands[i]!)⟩

def b1222_0 : List Nat := wordBlock 24 48 0xc90d23c90d19c90a75c907c7c90519c9026bc9025fc8ffbdc8fd0fc5f3f3c3636dc2e01fc2e015c148c0c14612c1460cc14364c1435ac140b6c13e08c13b5ac138acbeaad4bd20eabc1a4ebc1a48b1bffab1bd4cb1ba9eb1b7f0b1b7ebb1b542b1b294b1b28eb1afe6b02b58aea16eaea169ad17849395379104b29104ac8c44018aba198aba147e25457b11757b116b
theorem h1222_0 : d1222.checked b1222_0=true := by decide +kernel

def bad1222 : List Nat := b1222_0
theorem ok1222 : d1222.checked bad1222=true :=
  h1222_0

def codes1226 : Array Nat := (wordBlock 8 60 0xc1000000c10000000000000000000000c1000000c1000000c1000000c100c100c100c100c1000000c1000000c100c100c100c100c100 ++
      wordBlock 8 4 0x0).toArray
def d1226 : Chart :=
  let commands : Array Action := #[.empty, .directed .zero (.low 4)]
  ⟨[.tip,.tip,.run,.mark,.run,.mark],[2,14,49,14,49,14],(wordBlock 1 60 0x22002222aa22aa ++
      wordBlock 1 4 0x0).toArray.map (fun i => commands[i]!)⟩

def b1226_0 : List Nat := wordBlock 24 45 0xc2823ebadb45aca71a9b1bcc99772f982af796838a95cab2939d4c9348aa93074290365b8fc5b38f553d8f2fc58ebebb8e06378d9b2388bfcb889a1d8826f883e70782a58482a02e7fa9a47f80e27f5ea67e12887d293c7ab3997a689f77372177347d76e4387440f5714d1a6ffb7c6e6c506e619d68ca8f67360765df146520a964ddc664b2f7
theorem h1226_0 : d1226.checked b1226_0=true := by decide +kernel

def bad1226 : List Nat := b1226_0
theorem ok1226 : d1226.checked bad1226=true :=
  h1226_0

def codes1228 : Array Nat := (wordBlock 8 60 0xc100c100c100c100c100000000000000c100c100c1000000c100000000000000c100c100c100c100c100000000000000c100c100c100 ++
      wordBlock 8 60 0xc100c100c100c1000000c100c100c100c100c1000000c1000000000000000000c100c100c100c1000000c100c100c1000000c100 ++
      wordBlock 8 8 0xc100c1000000c100).toArray
def d1228 : Chart :=
  let commands : Array Action := #[.empty, .directed .zero (.low 5)]
  ⟨[.tip,.tip,.mark,.mark,.mark,.run,.mark],[2,14,14,14,14,49,14],(wordBlock 1 60 0x2aa02a202aa02a ++
      wordBlock 1 60 0xaa2aa200aa2a2 ++
      wordBlock 1 8 0xa2).toArray.map (fun i => commands[i]!)⟩

def b1228_0 : List Nat := wordBlock 26 60 0x7a01d95e54c0b78ea765e3340778cae15e207fa7773fa5db09f376a454dd4e24b74fd9b1d12dae7431f6dd054987411cc9cfe13d737f0b5cdf98972aa045c8f34a71d9079c5519870c65c5c25b3a7095be5be58c16f63f09b745606dceab5b416a96ce38b1b2acea6c825c5b183916c50c75b133096a9f601aa7d7b6a8a94da6834869a0d09a6630f691d831a402ad6900a8da27e3f689b8c5a260ba689025da212e7687e079a117336832545a0abf266a92019a844b65b54619661b765334bd947a03 ++
      wordBlock 26 40 0x8909d7623cefb885d0a61f293286a996219046285d895a167657859d70a147eb084e35fa0f22b58395c220d90ca835c2420d68868271ae209c162820bd82075e45813b77602170c7f9d811fd41b07e8a26df8995f7e1cf35f84e447dc47d1f6d71c7cfb42df37c7f7c33371f0af797c2bdd9ed0da87b1be61eb68e97abe175eab53d
theorem h1228_0 : d1228.checked b1228_0=true := by decide +kernel

def b1228_1 : List Nat := wordBlock 26 60 0x9f2abe27c9d929f1d5067a528d9cd1c926f6fcb9b6360e6aaf1f9aaa77e6aa73f991b05263bbf798e6f02639107981477a5ff1e897fb23e5f7e889790e765dd9eb97665f65d96d496940da5a07ea9638f42544c6e94aa4fa4e96f39392f3e4e00c49360bf24d1fac91b8ac246ad1e91908ca45611a90e64ae4338d890ae04e411e42903417e40d0598f81d863bb2078ec85be3994e18deff763206238c655b631700d8c2d1e63061598bd23562e8d418abf58e2a41cf8a8a682267267899c98a26072f ++
      wordBlock 26 40 0xc8863272008e1c6fa46317ae6ac3fb7ff0fecd9c27bf77053a30c0ca903011a58bf3ea3efaa229bbe3ce2ed2e84bb4b0e2e82de0ba0216ad68000b4b230ad0e664b41f6f6d06da9b36331ec75d2db1534bac33d4db068dbab9c6f0ad870c6b61a47ac445b6b07b5ca76f0929d0de0a74175a996408a5bee268e5e54a384d22804cc6
theorem h1228_1 : d1228.checked b1228_1=true := by decide +kernel

def b1228_2 : List Nat := wordBlock 26 1 0x324287d
theorem h1228_2 : d1228.checked b1228_2=true := by decide +kernel

def bad1228 : List Nat := (b1228_0 ++ (b1228_1 ++ b1228_2))
theorem ok1228 : d1228.checked bad1228=true :=
  (PointBits.Chart.checked_append _ h1228_0 (PointBits.Chart.checked_append _ h1228_1 h1228_2))

def codes1230 : Array Nat := (wordBlock 8 60 0xc100c100c100c100c1000000c1000000c100c100c100c100c1000000000000000000c100c100c100c1000000000000000000c100c100c100c100 ++
      wordBlock 8 4 0xc100).toArray
def d1230 : Chart :=
  let commands : Array Action := #[.empty, .directed .zero (.low 4)]
  ⟨[.tip,.tip,.run,.mark,.run,.mark],[2,14,49,14,49,14],(wordBlock 1 60 0x2aa22aa00aa00aa ++
      wordBlock 1 4 0x2).toArray.map (fun i => commands[i]!)⟩

def b1230_0 : List Nat := wordBlock 24 27 0xc83414c02a04b003299d970b9c1a779a3ab493c2d48978a5880c428548d6853899848d427c254d78ae557888d17880e076536572ac4a729ef4723bbe7104e56b4b286b486969d94f69d3d167f1a667e977
theorem h1230_0 : d1230.checked b1230_0=true := by decide +kernel

def bad1230 : List Nat := b1230_0
theorem ok1230 : d1230.checked bad1230=true :=
  h1230_0

def codes1234 : Array Nat := (wordBlock 8 60 0xc1690000c1000000c1690000c1000000c1690000c1000000c169c100c1000000c100c100c1000000c100c100c1000000c100c100c1000000c100 ++
      wordBlock 8 4 0xc100).toArray
def d1234 : Chart :=
  let commands : Array Action := #[.empty, .directed .zero (.low 4), .directed (.low 3) (.high 3)]
  ⟨[.tip,.tip,.mark,.run,.run,.mark],[2,14,14,49,49,14],(wordBlock 2 60 0x60406040604064404440444044404 ++
      wordBlock 2 4 0x4).toArray.map (fun i => commands[i]!)⟩

def b1234_0 : List Nat := wordBlock 24 60 0x897d3b896df587deac87a63c8644ac85c154854e338515c385130c811e4480f8a48082b28017a27ff2027f190d7ef8cd7eee197eab3d7ea33b7e8db87e6acb7e1fe37de7737d03ce7c5d937c2bcb7bda457b79e479eff479ca547906e1777d0376e42c76dc2a76b68a71a2e47152a0713fd0709c426fc8c26fc35b6fb5f26b98d36b936c6af7ec6aed2c6a749b6a27136a245c698b966920712b506c2b50502b500a245a0f2459e524592115eb0a15e9e415e9d6 ++
      wordBlock 24 40 0xa8fa60a3e6bba30061a1f9c4963b3e9602ce95bff795bd4a957cce953ca694b6ae94a3de94a12e9478df942e0193f59193b00c939d3c932cc491e85991650b909c3e9025f38f801d8e8f018e742d8e5bef8e4e8d8e0bbd8df8ed8d88658d75958cffbd8cef9d8cea438c66f08c41508bfe7b8b605989d66f
theorem h1234_0 : d1234.checked b1234_0=true := by decide +kernel

def b1234_1 : List Nat := wordBlock 24 20 0xc846a0c77dd0c6e7b5c679e5c5ee8bc1be9cc09266c04f8cbfb6c6beb2d4b88882b81555b79203b36214b2bbd4b24343b0e711b028a4ab079aa9c0d5
theorem h1234_1 : d1234.checked b1234_1=true := by decide +kernel

def bad1234 : List Nat := (b1234_0 ++ b1234_1)
theorem ok1234 : d1234.checked bad1234=true :=
  (PointBits.Chart.checked_append _ h1234_0 h1234_1)

def codes1236 : Array Nat := (wordBlock 8 60 0xc100c10000e3c187c100c10000e3c187c100c10000e3c187c100c100c100c1e3c100c1e3c100c1e3c100c1e3c100c1e3c100c1e3c100c1e3c100c1e3 ++
      wordBlock 8 4 0xe3c187).toArray
def d1236 : Chart :=
  let commands : Array Action := #[.directed (.low 1) (.low 5), .directed .zero (.low 4), .empty, .directed (.high 3) (.low 3)]
  ⟨[.tip,.tip,.mark,.run,.run,.mark],[2,14,14,49,49,14],(wordBlock 2 60 0x668766876687666464646464646464 ++
      wordBlock 2 4 0x87).toArray.map (fun i => commands[i]!)⟩

def b1236_0 : List Nat := wordBlock 23 60 0xd7319dad2ca359c336af7e9d5bfd7aae99f51386e9f6afd3574f91831723031e45e5dc8ae6791552721ab2dca1a3b8eae171d2b2e39305c713ab8e07d53f066a7d17d4f40fa9e44b5343fea67bbcd27699a3edb34779668cd7cd194d9a131915d60e2ba90c5681d8acf771582ea2affb3de8eb7bd112f6b061ed5793da96a7b5088c6400d8c70cb15cc856d0b6ad99c5498fca927e3524d7a901b5d202d89c888b38bf74717d60ada6215b462 ++
      wordBlock 23 40 0xfbc995f2580fe3934fc5d93f7b48bef68efdbcf27b5444f622dbebda5bcc51df98a2ff31423e61347c9ce4f936f7eee463dd7de3b9cec76dedce952a5d1a4bfa3491f3e32ee7c657caa673954c072a97ae54df9ca05e393b5771d5fae38655c676b37e0416eaf56dc0217b8041b640ec6c81d2
theorem h1236_0 : d1236.checked b1236_0=true := by decide +kernel

def b1236_1 : List Nat := wordBlock 24 60 0x8e31338e10e58e0bb38df6398df36f8de3778dd0b38d9a058d99f78d95a58cea448cea438cea3f8cea3e8cc4bf8c81c98c6ef98b60598b60548af7df8aba1589d66f89b0cf89a059896df5895b2586cfe886c80886c7fa86c7f086bd2686b7eb8654cf8641d8861c5f851b2e84cae583b42683b41c82a82b82a825813e47812904811e3e8106058100d380e08180ce3d80ce2180c88d7f265f7eee1b7eee197eee117eee0f7e8dbe7e6acb7e681e7e555c7e0a6a ++
      wordBlock 24 40 0x9ef8c69ef8c1993ef2993ee898508398507797977097976a96434596387f9630829605939602c995f83d95d37d95d35395c7f395bd4e95bd4a95bd4895bd4495aa8894b6ae94b154948bd09478e493aab3937243932cc4932cbe9220c991e8599104b090e1bd909c3e90896e903f8c8e8f0b8e7c3b8e742d
theorem h1236_1 : d1236.checked b1236_1=true := by decide +kernel

def b1236_2 : List Nat := wordBlock 24 28 0xc90cefc8f7acc42c3bc2e01bc2e015c1461ac11b2bbc1a4dbc1a48bbb1d6b9a49cb9a496b75997b5cfb3b5cfadb1f839b1b807aea16caea169adbdc3aa03a9aa03a6a92002a68f7fa68f7ca2750ba27506a20c95
theorem h1236_2 : d1236.checked b1236_2=true := by decide +kernel

def bad1236 : List Nat := (b1236_0 ++ (b1236_1 ++ b1236_2))
theorem ok1236 : d1236.checked bad1236=true :=
  (PointBits.Chart.checked_append _ h1236_0 (PointBits.Chart.checked_append _ h1236_1 h1236_2))

end Seven.GateBits.Sparsebeta1betaPlan83
