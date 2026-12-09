module

public import Draft.Core.GateRowsData.Suffix22111
public import Draft.Core.GateRowsData.Suffix22211
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.AlphaIrreducible7Modes
public import Draft.Core.GateRowsData.AlphaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.AlphaIrreducible7Rows3

def input0 : Chunk := ⟨10,
      wordBlock 15 60 0x4ce6a0714222a4c58cd0a06348942b2858540ca8415292b565838b8a973234186878d119b1a374498d131aa6744e909d313a8a81e508ca5414af2c6358d8b58211942358507286a511ca8895332a8e60acc2b99565008bd9a804280c5ed4d901b22500aa01a101c20599205c453a72d6c ++
      wordBlock 15 24 0x2f16a152150c406984c46acc8d215e52b11222254a81584452a8265011b52a0456a8bc99b1d36426e950b5a206⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : AlphaIrreducible7Modes.m835.check models[1]! input0=true := by
  apply ModeRow.check_shared (columns := Suffix22211.fits)
  all_goals decide +kernel

def input1 : Chunk := ⟨14,
      wordBlock 15 60 0x60bcc1d1854b885710ce60dccab99a751cea6683a511aa257510ea2354c5a99d53a6e31dc6cc13d82a705ae11ac6078c171a36363c6e99c5739931b27122e255d2750d9a899513ae91e16cc6458c8f34ab1ab7086e98ddd1d0f5aa0b7356e8ae15ec50d9a3b3a731b57499748b0b5e691 ++
      wordBlock 15 19 0xd2a693a691a74bd73a6e95e332cd6b9dd18d9ba4b751b4376e335cd6ba4b85bb34b6713⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : AlphaIrreducible7Modes.m835.check models[1]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix22211.fits)
  all_goals decide +kernel

def input2 : Chunk := ⟨15,
      wordBlock 15 60 0xc15184630b76326d120c1c985631ac708ae119c2d3885732ae981d313a887718ee82835d0f2a887533aa835c63b8d97342e71611ac50b8a8315a6346c6c78dd3344668cce1d9ccb3a631b071294362a255d26712b436aa26544ec2d98c8b34ab99074c6ea32a22e11ec2bd8c198dae16b ++
      wordBlock 15 28 0xb1bdac89839b4887b594c1b1b36716d221a46b5b1b85ec2e98ccb35a66b5cee8c2a18d43884774b43c2990544da995540ae6b5d16⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : AlphaIrreducible7Modes.m835.check models[1]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix22211.fits)
  all_goals decide +kernel

def input3 : Chunk := ⟨17,
      wordBlock 15 60 0xc64d8d872b4e69660bcc2a58d4b1ac708ce141c2d3885710ce981d313a8e7718ee65dd1505ea0e543ca87a511aa88d5316a6654cea9d35422e685cecc2358567142e362ce219d333a8d44aba4cc6c98da3891712ae921d2750d9a1b5513b0b4e16cc6459a56e316286c60d748b1906691 ++
      wordBlock 15 27 0x18dc69835672b2219c598ccb8997332e969d2f5ce9c56b8ccb35ae7746768e651d46d070a1bb4c82a215502b1b5719ae8b6281⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : AlphaIrreducible7Modes.m835.check models[1]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix22211.fits)
  all_goals decide +kernel

def input4 : Chunk := ⟨21,
      wordBlock 15 60 0x774141ca8795119a99d540ea835529b8ab7182e365cd0b9c5744705660b5c233846b095e159c5078a1715062b4c6c79a23346670ece659d458d83894749b4362a255d26c2d18c87349b1b47122e255d24544ca89d748f1916323cd2ac2adc41b990a0eb5116a64611ec60d9c458dad0de ++
      wordBlock 15 18 0x1a445260d221735b0ac6361ce96c17983930ac6358e115c23385a732ae989d4cbb8c⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : AlphaIrreducible7Modes.m835.check models[1]! input4=true := by
  apply ModeRow.check_shared (columns := Suffix22211.fits)
  all_goals decide +kernel

def input5 : Chunk := ⟨22,
      wordBlock 15 60 0xc2e58d0f35ae7746768e24dcca3c95a2314c82a655cd6c2318563180e361cd179a5b591b0b56352c6b1c42b8867334ea21d473b8c77455332a6754e9aa075422e885d11c13d82d70ace15ac50b8a83181e362ce919dc98d93891712b4366e91e16ccd2ac2adc41d0f5712185af1906691 ++
      wordBlock 15 31 0xe6098583984a26153ab198e773d12ac2b9dd0bda2a5e95336a80dcd4c15d9217488695ad633ad318cd3899713ce665d4f3b9aa1d9531ae94dd2b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : AlphaIrreducible7Modes.m835.check models[1]! input5=true := by
  apply ModeRow.check_shared (columns := Suffix22211.fits)
  all_goals decide +kernel

def input6 : Chunk := ⟨24,
      wordBlock 15 60 0xb8cd74970546158c2dd8a07180e361cad39a2f44830a9708ce60dccab99a7510ea8ddd1505ea0d741d288cd443a88d540ea845c63ba217447054e11ac2b38a0f181e305c68d8d8f3886748ce9985a18d93891749d5132a276169c2d98c898d5b883aa0b857b1b0674e636ae241d266691 ++
      wordBlock 15 28 0x6131542b158e7737b4549d324468836132e179c4cb985773541b2a365d29ba578ccb19ab0a86366e111c49bba5a2314c82a81564e⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : AlphaIrreducible7Modes.m835.check models[1]! input6=true := by
  apply ModeRow.check_shared (columns := Suffix22211.fits)
  all_goals decide +kernel

def input7 : Chunk := ⟨0,
      wordBlock 15 51 0x5410ad7191e46c48d8d420a95d85050bce255c4cc899c4478bd49903374281d512322744c8c9d896ad40ab890b12a6541caf499a85408a8d17032e266e54dd2a6734e96a11143a2c4658cd0a06154cc8699ac540cd8d1b1e4ce856a54ad42f4⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : AlphaIrreducible7Modes.m845.check models[1]! input7=true := by
  apply ModeRow.check_shared (columns := Suffix22111.fits)
  all_goals decide +kernel

def input8 : Chunk := ⟨1,
      wordBlock 15 59 0x12bce04440a8891512a8ad7191e363081c9338274d52bb03d2179c4cc899d32a2669911e2b506640d81a27446c0991943929588509121624446ce95972bd264295a22b545c0cb899b15363a990d339a8745298a5716334a8d999d3358a819506363c6e80dd127482a0b0a1a17a4cac⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h8 : AlphaIrreducible7Modes.m845.check models[1]! input8=true := by
  apply ModeRow.check_shared (columns := Suffix22111.fits)
  all_goals decide +kernel

def input9 : Chunk := ⟨3,
      wordBlock 15 51 0x85650ad2d59815302b207a4af22a025680bd4991a33206c7103aa24644c09d29632ad5a890b12223474ad195e93350a81151a374aa11143a294c52b90a06154ca8d991d32b8ad61b1a374099d133aa84552b32a38ad497913632a56a14342f4⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h9 : AlphaIrreducible7Modes.m845.check models[1]! input9=true := by
  apply ModeRow.check_shared (columns := Suffix22111.fits)
  all_goals decide +kernel

def input10 : Chunk := ⟨7,
      wordBlock 15 56 0x506a46aca1a979632066e84ed6202b406a8579415ab59815703d6242ca8395972bd2642ccaa2a345688b819793346a6c74dcaa62b4ec6a5314ae2d4e5abd0b4650eca85959b2b5666b15032c6a6e8931aa74c58570a0e142c2f285eb32aca8295a92c645e453a72d62⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h10 : AlphaIrreducible7Modes.m845.check models[1]! input10=true := by
  apply ModeRow.check_shared (columns := Suffix22111.fits)
  all_goals decide +kernel

def input11 : Chunk := ⟨8,
      wordBlock 15 53 0x42f323566440d8e23605064a5216b2c01e843d0b42242c4c895972bd2642ccaa99a85068a1917a32f566c14d8a9b1d4e969d8d4a6295c585cb53a546cc1e995d3338ad595ac2e205c54d0d1a1e4e909d316b02d63850b0bca56415052c650a1a17a4cac⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h11 : AlphaIrreducible7Modes.m845.check models[1]! input11=true := by
  apply ModeRow.check_shared (columns := Suffix22111.fits)
  all_goals decide +kernel

def input12 : Chunk := ⟨9,
      wordBlock 15 54 0x2256102b2f2c6c70dd0a02b42bc8d81318a94852b0b5316b2c0ab81eb0ab2178448589912b2e642962b2c666c14d8e9b954c66a5314ae2d4e5abcb59a140c2a985a30bc656acaf5999c50acb8817954e909d31614ac2b85eb32ae66815052b5268653a74a8c⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h12 : AlphaIrreducible7Modes.m845.check models[1]! input12=true := by
  apply ModeRow.check_shared (columns := Suffix22111.fits)
  all_goals decide +kernel

def input13 : Chunk := ⟨10,
      wordBlock 15 55 0x6644d0c215946c498c1614101e28505404a8c97962f526468d8e1ba142bc9d2940c28325a98b59600f40f5843d0a1215642d089531320a1514322a045468dcaa94c585cb53a140c2f1959b2b5657acc86999c5e54d0f274c52b30bd650d4cd099a256a4b191791⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h13 : AlphaIrreducible7Modes.m845.check models[1]! input13=true := by
  apply ModeRow.check_shared (columns := Suffix22111.fits)
  all_goals decide +kernel

def input14 : Chunk := ⟨11,
      wordBlock 15 52 0x899c50a0c81a01e405680d5314a74a5030a0ad41942d085e11322368cacb990a5408a8d15a22b545c0cbd197ab372a6e95315a6334e969d8d60f428185530bc650ecad595eb32ba6671503343c6c6931aac29943d2b226684cd12a0a58c8d0ca95a⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h14 : AlphaIrreducible7Modes.m845.check models[1]! input14=true := by
  apply ModeRow.check_shared (columns := Suffix22111.fits)
  all_goals decide +kernel

def input15 : Chunk := ⟨12,
      wordBlock 15 57 0x263056c512ae3684a18285058a4bcb1b1c40568579318a74a5030a0ad6a6428485a11322541caf499545408a8d16332f265ead319a74b4ec6a5314ae2d5e5acd0866140c2a985a30bc666715ab2b589d314af2c29959d32a6655ccd028526c64dd1a74e5ac50bd250ccacc⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h15 : AlphaIrreducible7Modes.m845.check models[1]! input15=true := by
  apply ModeRow.check_shared (columns := Suffix22111.fits)
  all_goals decide +kernel

def input16 : Chunk := ⟨13,
      wordBlock 15 49 0x1b1c406a8d814192958815703d6156448889532b2e60d4c8c28645468ad115aa2f266c74dca9ba54c5698cd4a6295c85032876542caf52a0656acbca9ba24c6a9d214acac2b5ac10a0e17942f5951132a665595052e226e8d6b14cd5⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h16 : AlphaIrreducible7Modes.m845.check models[1]! input16=true := by
  apply ModeRow.check_shared (columns := Suffix22111.fits)
  all_goals decide +kernel

def input17 : Chunk := ⟨21,
      wordBlock 15 51 0x46acbcb19033a2a81d50af22344c5300d6055c21e88531216541cc8599545408a8d17a3360a6c55315a6334ec6a0b141a2d4e5acd0866114c231943b28d6546cc1e985c540ca8315ac2c6858d4b8aa845585308d61429a1937469d394ad4234⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h17 : AlphaIrreducible7Modes.m845.check models[1]! input17=true := by
  apply ModeRow.check_shared (columns := Suffix22111.fits)
  all_goals decide +kernel

def input18 : Chunk := ⟨22,
      wordBlock 15 50 0x11b0402b806b12162444c85991850c8a8d15a22f465ead315a8745298a57160f2c2e946b2a3660f4c2e2a065418ad595ac2c6858d4bca9b1a363c6e80dd126754e909d3140f28455ac108ca142ca8898565414b191ba3503508d25464cac⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h18 : AlphaIrreducible7Modes.m845.check models[1]! input18=true := by
  apply ModeRow.check_shared (columns := Suffix22111.fits)
  all_goals decide +kernel

def input19 : Chunk := ⟨23,
      wordBlock 15 49 0x23634c52a52210f423089113230b199ba54e969d8d416284450e8b5396af422984632876546cc1e985c50acad616342c6a5e40bca9a1e374099d53a42845508ca5654af2c2b5ac108d6142ca1e985330aca829a194e9ca10d6164234⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h19 : AlphaIrreducible7Modes.m845.check models[1]! input19=true := by
  apply ModeRow.check_shared (columns := Suffix22111.fits)
  all_goals decide +kernel

def input20 : Chunk := ⟨24,
      wordBlock 15 48 0x206a5404ad0179633206c7112326294c8c9d2940c2c455a98b56a00f403584610a12254cc8c2a045468ad5295c585cb59a10cc2818553287651acc1e985c58d4bc81b1e37406e8933aa845508ca5654af4232943450a4b191711⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h20 : AlphaIrreducible7Modes.m845.check models[1]! input20=true := by
  apply ModeRow.check_shared (columns := Suffix22111.fits)
  all_goals decide +kernel

def input21 : Chunk := ⟨25,
      wordBlock 15 53 0x179632066640e8aa02b46c098a53b12832529102ae10f42308853121660d4caa2a3456a8b159633360a6c54d8ea6434e969d8d617421984532a16546cc1e2856540ca8317152f206c78dd02748503ca565615ad605ac708ca142ca1a943d32aca149a19⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h21 : AlphaIrreducible7Modes.m845.check models[1]! input21=true := by
  apply ModeRow.check_shared (columns := Suffix22111.fits)
  all_goals decide +kernel

def input22 : Chunk := ⟨26,
      wordBlock 15 53 0x2b628153123088f16292f2c640cc8d1b11403c80ad11a23604ec4a56200f402b84610a12254ca1c991932a8a81151a2c665ead339a74b4ec6a0b141a2c2e84330a06154cc1e985c540cad595ac36346c793a6281e52b2b0a56b02d6398565c44d8cca8c⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h22 : AlphaIrreducible7Modes.m845.check models[1]! input22=true := by
  apply ModeRow.check_shared (columns := Suffix22111.fits)
  all_goals decide +kernel

def input23 : Chunk := ⟨27,
      wordBlock 15 51 0x8d896acc0a9286a56a0c81999040ea8d814a42958815708c224444a9951732166464caa2a045468b899b95374a9d2d3b1a82c5088a1d14ae4281943b2a34ad616342c6a5e40bca9b1a374099d133aa74852b308d6141ccab3632b0b16b14234⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h23 : AlphaIrreducible7Modes.m845.check models[1]! input23=true := by
  apply ModeRow.check_shared (columns := Suffix22111.fits)
  all_goals decide +kernel

def input24 : Chunk := ⟨49,
      wordBlock 15 51 0xe209d3a3a8377234bd29835441b9997416e8a5d1ac11d8c1318f66a9ce0d9d8b481e95a7088ea15d46bba5aa05719ae675d16c5038aa7389e74b60e8c6a5c42b8867322e655d4750f4a999533aa81d506c153856b182e362c6c6c2ae83ad11e⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h24 : AlphaIrreducible7Modes.m845.check models[1]! input24=true := by
  apply ModeRow.check_shared (columns := Suffix22111.fits)
  all_goals decide +kernel

def input25 : Chunk := ⟨50,
      wordBlock 15 52 0x691d4c15a42bcaca0c7745308ae2accd15a40f48838747118e2b1d46d070a2214462a315472b8cd733ae835d16ba3d82a30a46158ce079c4d8393885710cea21d473ba2a0e543d2a6654ceaa0d718f181e305ce98e10dcc83a63aa0b847b1836360⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h25 : AlphaIrreducible7Modes.m845.check models[1]! input25=true := by
  apply ModeRow.check_shared (columns := Suffix22111.fits)
  all_goals decide +kernel

def input26 : Chunk := ⟨52,
      wordBlock 15 52 0xa0cda5675ad308e70e55466e8a62acc9539a1b3b1695ad6b2c641c3a39947358ea15d46bb95a0c1518aa6554f2b88d719b154e311c6b38d8583931a96358e219cc8bba0774543d288cd446ba2382b30ace15ac50b9a233a63075732151173476711⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h26 : AlphaIrreducible7Modes.m845.check models[1]! input26=true := by
  apply ModeRow.check_shared (columns := Suffix22111.fits)
  all_goals decide +kernel

def input27 : Chunk := ⟨56,
      wordBlock 15 51 0x1740f1ad695e6346d6a5c413da27b59447697a56f2b23574170a76366d2b5ad335acb994750aea35dd2d4f2aa05546ae675cd6c6c39aaf381e7136352c6b1c42b991732b43d2a6654ceaa0785670ad6303c60b9c573a6388377475417055e15e⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h27 : AlphaIrreducible7Modes.m845.check models[1]! input27=true := by
  apply ModeRow.check_shared (columns := Suffix22111.fits)
  all_goals decide +kernel

def input28 : Chunk := ⟨57,
      wordBlock 15 57 0x6b5c6b56f6ae9795305a99754135af6b606346d215a4438827110e6aded650f3a5e95bcac885d05ba2984570a762acc6098c431b36686cd15a441c4639947358ea15d46d118a995733ae6b60a8c29185633b1b885710cea21d4750f2a1e95332a676363ce2b54170af6286⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h28 : AlphaIrreducible7Modes.m845.check models[1]! input28=true := by
  apply ModeRow.check_shared (columns := Suffix22111.fits)
  all_goals decide +kernel

def input29 : Chunk := ⟨58,
      wordBlock 15 57 0x52d17b5343c688e5305aa09734f0ae6b5ed6c0d215c443caca1e77416e8a614ec5598c43254e883d221ad65854388c7158ea15d46bba5a1e1444288c5cceb9ad82a30a46160c5038d671b0e683cd56e645ccad4ceb9a38567141e305ce219c55855b883a1eb54170af674e⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h29 : AlphaIrreducible7Modes.m845.check models[1]! input29=true := by
  apply ModeRow.check_shared (columns := Suffix22111.fits)
  all_goals decide +kernel

theorem span835 : AlphaIrreducible7Modes.m835.Ranked models[1]! AlphaPrefixes.p31 5 12 :=
  (((ModeRow.Ranked.leaf (j:=5) (ids:=AlphaPrefixes.p31) input0 (by decide +kernel) h0).append ((ModeRow.Ranked.leaf (j:=6) (ids:=AlphaPrefixes.p31) input1 (by decide +kernel) h1).append (ModeRow.Ranked.leaf (j:=7) (ids:=AlphaPrefixes.p31) input2 (by decide +kernel) h2))).append (((ModeRow.Ranked.leaf (j:=8) (ids:=AlphaPrefixes.p31) input3 (by decide +kernel) h3).append (ModeRow.Ranked.leaf (j:=9) (ids:=AlphaPrefixes.p31) input4 (by decide +kernel) h4)).append ((ModeRow.Ranked.leaf (j:=10) (ids:=AlphaPrefixes.p31) input5 (by decide +kernel) h5).append (ModeRow.Ranked.leaf (j:=11) (ids:=AlphaPrefixes.p31) input6 (by decide +kernel) h6))))

theorem span845 : AlphaIrreducible7Modes.m845.Ranked models[1]! AlphaPrefixes.p32 0 23 :=
  (((((ModeRow.Ranked.leaf (j:=0) (ids:=AlphaPrefixes.p32) input7 (by decide +kernel) h7).append (ModeRow.Ranked.leaf (j:=1) (ids:=AlphaPrefixes.p32) input8 (by decide +kernel) h8)).append ((ModeRow.Ranked.leaf (j:=2) (ids:=AlphaPrefixes.p32) input9 (by decide +kernel) h9).append ((ModeRow.Ranked.leaf (j:=3) (ids:=AlphaPrefixes.p32) input10 (by decide +kernel) h10).append (ModeRow.Ranked.leaf (j:=4) (ids:=AlphaPrefixes.p32) input11 (by decide +kernel) h11)))).append (((ModeRow.Ranked.leaf (j:=5) (ids:=AlphaPrefixes.p32) input12 (by decide +kernel) h12).append ((ModeRow.Ranked.leaf (j:=6) (ids:=AlphaPrefixes.p32) input13 (by decide +kernel) h13).append (ModeRow.Ranked.leaf (j:=7) (ids:=AlphaPrefixes.p32) input14 (by decide +kernel) h14))).append ((ModeRow.Ranked.leaf (j:=8) (ids:=AlphaPrefixes.p32) input15 (by decide +kernel) h15).append ((ModeRow.Ranked.leaf (j:=9) (ids:=AlphaPrefixes.p32) input16 (by decide +kernel) h16).append (ModeRow.Ranked.leaf (j:=10) (ids:=AlphaPrefixes.p32) input17 (by decide +kernel) h17))))).append ((((ModeRow.Ranked.leaf (j:=11) (ids:=AlphaPrefixes.p32) input18 (by decide +kernel) h18).append ((ModeRow.Ranked.leaf (j:=12) (ids:=AlphaPrefixes.p32) input19 (by decide +kernel) h19).append (ModeRow.Ranked.leaf (j:=13) (ids:=AlphaPrefixes.p32) input20 (by decide +kernel) h20))).append ((ModeRow.Ranked.leaf (j:=14) (ids:=AlphaPrefixes.p32) input21 (by decide +kernel) h21).append ((ModeRow.Ranked.leaf (j:=15) (ids:=AlphaPrefixes.p32) input22 (by decide +kernel) h22).append (ModeRow.Ranked.leaf (j:=16) (ids:=AlphaPrefixes.p32) input23 (by decide +kernel) h23)))).append (((ModeRow.Ranked.leaf (j:=17) (ids:=AlphaPrefixes.p32) input24 (by decide +kernel) h24).append ((ModeRow.Ranked.leaf (j:=18) (ids:=AlphaPrefixes.p32) input25 (by decide +kernel) h25).append (ModeRow.Ranked.leaf (j:=19) (ids:=AlphaPrefixes.p32) input26 (by decide +kernel) h26))).append ((ModeRow.Ranked.leaf (j:=20) (ids:=AlphaPrefixes.p32) input27 (by decide +kernel) h27).append ((ModeRow.Ranked.leaf (j:=21) (ids:=AlphaPrefixes.p32) input28 (by decide +kernel) h28).append (ModeRow.Ranked.leaf (j:=22) (ids:=AlphaPrefixes.p32) input29 (by decide +kernel) h29))))))


end Seven.GateBits.AlphaIrreducible7Rows3
