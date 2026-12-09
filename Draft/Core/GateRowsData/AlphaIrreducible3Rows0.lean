module

public import Draft.Core.GateComputedColumn
public import Draft.Core.GateRowsData.Suffix21121
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.AlphaIrreducible3Modes
public import Draft.Core.GateRowsData.AlphaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.AlphaIrreducible3Rows0

def input0 : Chunk := ⟨0,
      wordBlock 15 60 0xa99d540ee68dd10c153846b0ace285c6078d8f344674c2a045c4cdd2a6334e96b0b963330707088ea35dd2c28185e32a366174cd6a231532ae3360a8c5039c4f3a595002b5a58d8bc91b1b3748a1014adad647080e201cc93a6477490a0217b4ac9a1ed446ea2054c9b8c9734b1b26749 ++
      wordBlock 15 60 0x5200a6496892dad72b6ed25dadc24094c92d6e6b24d929b4950b6a44d5adb95b7692ed6e02dc46d8bdb31b6676cda59bd8a1595ac2c6a5c40bca9a1e374498d533a274c503ca565615ac605ac6c2a58d63846710ae655d303a88774508d6142c2f2943d2a225674c2ba0e943ca88d5446 ++
      wordBlock 15 12 0x2f22b68a5a616892d925bd8d649b4936c89b253692792⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : AlphaIrreducible3Modes.m412.check models[1]! input0=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input1 : Chunk := ⟨0,
      wordBlock 15 60 0xc6c19a3b38894282f2ca0616b2b1ae7104e9861184acba1e75106e8a668a2a0056b4b89179236366e9133b27495036a1014adac2d58c8b59183b30ad635ae101c40399274c8ea25dd2423685010bda544cac9985b32b66695076a1ed5326a805c64b9a5744b08de15bc5018d93344e749 ++
      wordBlock 15 60 0x2b50a56217816d22dec5e38d649b0c4ca2b5556c92dad633ced92571cb4996b7328a6b250ebbb257692ed6e02dc2eb8cd3364e6d2cdec50a4ad4971134326e8d319274e5034a56963130757086e20dcc83a637518ee8e11a428685e92a3266ad11ea88b5322a82dc62b9ab7457055e11e ++
      wordBlock 15 3 0x6d8d3674d95⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : AlphaIrreducible3Modes.m416.check models[1]! input1=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input2 : Chunk := ⟨0,
      wordBlock 15 42 0x13a6291a5286b45613a42f594c733466d116892dec6b24db226c95324b4496d6ca6496b72d926c914292a0a6864dd1a6324e9ca069421c234850d30b266a95ad2c6c5c48d0d9b1b4cecb0b563242f6⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : AlphaIrreducible3Modes.m418.check models[1]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix21121.fits)
  all_goals decide +kernel

def input3 : Chunk := ⟨1,
      wordBlock 15 45 0x179536986e313a629905856b6561304a1e98573654ac016d236b66d9146929005a2509025adcd649b5a5c58d0e4284943899c93a728435858b18a11a4cac2a0056b4b1b171234366e9131b2840846d0a0217b4cd2⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : AlphaIrreducible3Modes.m418.check models[1]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix21121.fits)
  all_goals decide +kernel

def input4 : Chunk := ⟨3,
      wordBlock 15 35 0x6e321634dac2e6ca64968942c09ac90bc0a1495a92f226865339295a58c4b58a1434a1995993354a1695002c6c5e48dd226364cec9d254202c2d5ac908da544ccd2⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : AlphaIrreducible3Modes.m418.check models[1]! input4=true := by
  apply ModeRow.check_shared (columns := Suffix21121.fits)
  all_goals decide +kernel

def input5 : Chunk := ⟨7,
      wordBlock 15 48 0x522109825b194802b005a24b6916f62e6c6d24dada6f651a4a4014a02d125b48b6b6120427694c92a6e5adcda49b5a5404ad4284285e05c44d8ca67258c52a3265615002b5a6c6cdd226764e92a1014adc28085ed2a26656ccd2⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : AlphaIrreducible3Modes.m418.check models[1]! input5=true := by
  apply ModeRow.check_shared (columns := Suffix21121.fits)
  all_goals decide +kernel

def input6 : Chunk := ⟨8,
      wordBlock 15 38 0xd64a9405324b6925724ce49ac89d294ac4a8b2b525c44bc89b1952b4b58a14342f494332b3266a942d2a0058d8bc91b1b374898d93a4a95b585ab59211b428085ed2a26656ccd2⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : AlphaIrreducible3Modes.m418.check models[1]! input6=true := by
  apply ModeRow.check_shared (columns := Suffix21121.fits)
  all_goals decide +kernel

def input7 : Chunk := ⟨10,
      wordBlock 15 43 0x12d30a40168936926d914a029925b24b6b613b4a6496932d6e5b24d649b2536b4a80a95898545414b19171136326e8d319274e5034a10d616423498585400ad69636343698d933b2749585b0a0250dca89⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : AlphaIrreducible3Modes.m418.check models[1]! input7=true := by
  apply ModeRow.check_shared (columns := Suffix21121.fits)
  all_goals decide +kernel

def input8 : Chunk := ⟨14,
      wordBlock 15 42 0x1d0dbb5b76c8ee6ee16dcadb9db764aed6e636cced9adb364e6f6ceece64ea66e0aec6cce10dd31bba3a1eb5416e8ae15ecd1cc1d98d6b99274c8ea2687b511ba9937192e8960adc2b78d93344e712⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h8 : AlphaIrreducible3Modes.m418.check models[1]! input8=true := by
  apply ModeRow.check_shared (columns := Suffix21121.fits)
  all_goals decide +kernel

def input9 : Chunk := ⟨15,
      wordBlock 15 38 0x2ecae274c568c0d9dadd01bb95b7692ed6e636cda59bdae32e284ce2cc1d5c21b99074c6ea3288f5445a991718b08f6306ce9cc2b58d6b8407100ee92e695d12c15b856f1406364⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h9 : AlphaIrreducible3Modes.m418.check models[1]! input9=true := by
  apply ModeRow.check_shared (columns := Suffix21121.fits)
  all_goals decide +kernel

def input10 : Chunk := ⟨17,
      wordBlock 15 41 0x511abb598d8b339302db85b72b6e76dda4c05b98db37b67527084ee86e6a6716ce9543d688f54c8b8c5735708f6286c60d9a3983b30ad7080e649d44bba4a0ed5326a8060adc6018d93344e712⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h10 : AlphaIrreducible3Modes.m418.check models[1]! input10=true := by
  apply ModeRow.check_shared (columns := Suffix21121.fits)
  all_goals decide +kernel

def input11 : Chunk := ⟨21,
      wordBlock 15 33 0x3b5bbb4976b715266d2cdece10aa80e284ce2ce20dcc83a8ca0eb5116a6460abc23d8c1b1b03076615ac6b5d44bba4a1ed446ee325cd2ba25856f344e712⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h11 : AlphaIrreducible3Modes.m418.check models[1]! input11=true := by
  apply ModeRow.check_shared (columns := Suffix21121.fits)
  all_goals decide +kernel

def input12 : Chunk := ⟨22,
      wordBlock 15 37 0x3b1b76b6ed92a84dc2db95b7392e76dd92c05b88db17b6636cdecee86a80dcd4ce94e20e87adcd5c1578a1b1b0668ece22c2b5c403992a1ed446ea64d500b9a5846f1406364⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h12 : AlphaIrreducible3Modes.m418.check models[1]! input12=true := by
  apply ModeRow.check_shared (columns := Suffix21121.fits)
  all_goals decide +kernel

def input13 : Chunk := ⟨24,
      wordBlock 15 36 0xa06d5426e16dd92bb5b98db33b677675174476a80b1ab7086e20ddd1d505ba2b82af0af6360ce239d3983b31ad7324e991d44d076aa017192e896280c6c99a273896749⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h13 : AlphaIrreducible3Modes.m418.check models[1]! input13=true := by
  apply ModeRow.check_shared (columns := Suffix21121.fits)
  all_goals decide +kernel

def input14 : Chunk := ⟨0,
      wordBlock 15 60 0x4c669d2d4222c2e6150e111cca3a8d774b0a06178ca1d951b335a88c54caaa05719ae6b60a8c2318a07389e74b285a5400ad696362f246c6d33b27495036a1014adad6460ecc2b58d6b8807324e991dd2428085ed2a26564ccad99a543da88dd440a993734ae8960adc6018d93344e749 ++
      wordBlock 15 60 0x96c935926c94da4ab5b76b717b66f6285656b0b881a1e36346e8931aa6744e98a07942329595856b1816b1b0746152e119c42b99574c0ea21dd14235850b0bca50f4a88959d30ae668d074a1e5511aa675503b8c17346e88611ac2b38a17181e363cd119c433a615022b5458ccb899ba5 ++
      wordBlock 15 9 0x142e503b08ccb649b645a24b649cadca64⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h14 : AlphaIrreducible3Modes.m420.check models[1]! input14=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input15 : Chunk := ⟨0,
      wordBlock 15 60 0xaa11738b05ae2a0c6e85014a8015ad2e245e48bd91b23374898d932727495006a1014adac2d58c8b5916b63076635ac6d5c2038807120e649d263a647512ee92103423685010bda50dca8995932b6664accd2a1bd43da88dd440a8915326a805c64ba25748b08de15bc2d78a031806364 ++
      wordBlock 15 59 0x55a4b4896d22dec6b24d6ca7b251b4b4896c92da45b5ae86dd91bb4976b6ed921da4a4c96932d6e6b24d6ca06d5016e16dc95bb257692ed6e01bc05b881b31b664ecd939b4b37b15852c1c5cc8d119b8c4ea2a50d60aac6c60bcc2d5c28399a77190b1a54ccc1599c5417a895d4e9⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h15 : AlphaIrreducible3Modes.m424.check models[1]! input15=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input16 : Chunk := ⟨0,
      wordBlock 15 60 0x4ea2a14160ab0b575330a821634a239533338aa74d508b8d9738b095e2a0c6e99cc8a02942d2a0058d8bc917b234366c6cd91a64e4ceca00d4202c2d5ac8b5b183b31ad636ae101c4038907324e931d323a897749081a1404ac9992b437a87b511ba8815122a64dd12c15b856f1906689 ++
      wordBlock 15 60 0x2d125ed4d6c9b2036446d25324264c4deca01546928da5a24b4896b5ad925b48e00dc48b95b7490ed25dadc240876929325324ada95bd2d6e5b24c90992335926b64dada06d4366a02d44cb85b7482ec95da4bb5b806f06f6169c2d9881b17b6322c64798db32766c9cda45420b071b8c ++
      wordBlock 15 15 0x6b793dacd6b341c985661196d15b452d32a81e285cd9d282e6129569⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h16 : AlphaIrreducible3Modes.m426.check models[1]! input16=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input17 : Chunk := ⟨0,
      wordBlock 15 60 0x959930b288f5445a9915416e6add15c1578a1b1836360cd1d9c473a71796363899c540c2d65635ce20a565ccaaa8838577182142d2a0056b4b1b1a1b374898d933b27495036a56d616ac6460ecc2b5c40399274c8ea2611b428085ed286e616ccd2a0ed446ea2054c9ba2582b71b26689 ++
      wordBlock 15 60 0x36929b2546929005236a6496892da45b5ac0b581b3a1b7692ed6ddb2424084ed29925a4cb5b96c935926c94da4a03740dae16dcadbb2576b700de02dcc6d99db364e6d2cdec50a4a8297112f226864d8c9ba34c6499c93a7281a5086b58983ab1ab7086e20dcc83a637518ee8e11a4286 ++
      wordBlock 15 38 0x1dae5daacde2e2aaa30d471c6298c70b791b4c4d9ca40d6d63b4c76b3091a5accb639b2b768aed666d1cde456a0dd0a74a52b0e64e1784a8b99a953371b314802d125b24b6916f6⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h17 : AlphaIrreducible3Modes.m434.check models[1]! input17=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input18 : Chunk := ⟨0,
      wordBlock 15 36 0x29125a24d64a9125324b4496c9426486c929925b214292a0a6864dd1a6324e9ca069421c234850d30b266a95ad2c6c5e48d8da6765036a56d616ad6485ed286e564ccad⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h18 : AlphaIrreducible3Modes.m436.check models[1]! input18=true := by
  apply ModeRow.check_shared (columns := Suffix21121.fits)
  all_goals decide +kernel

def input19 : Chunk := ⟨1,
      wordBlock 15 44 0x28566d30db1a6345056a4416b1c3a0959c520146929005224b4496d6c24084c90d925324b5b96c93690b8b1a1c58ca99c93a728435858b18a11a4a8c98585400ad696362e24a06d420295b846d0a0217b4cd2⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h19 : AlphaIrreducible3Modes.m436.check models[1]! input19=true := by
  apply ModeRow.check_shared (columns := Suffix21121.fits)
  all_goals decide +kernel

def input20 : Chunk := ⟨3,
      wordBlock 15 40 0x85eb2878a449b494f24a401489424086c9364a6d217164c629d2942142f099a856a4bc89a1952b4b18a14342f495993354a1695002c6c5c48dd226364e92a101616c2f695132b26656ccd2⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h20 : AlphaIrreducible3Modes.m436.check models[1]! input20=true := by
  apply ModeRow.check_shared (columns := Suffix21121.fits)
  all_goals decide +kernel

def input21 : Chunk := ⟨7,
      wordBlock 15 39 0x1091a5b1cd9529005224b4496f63692a34948029125a24b6b6120426487492d6ca8095a82e2ca10a1424a8b363299ca65615002b5a6c6cdd226764e92a1014adac6485010bda656ccd2⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h21 : AlphaIrreducible3Modes.m436.check models[1]! input21=true := by
  apply ModeRow.check_shared (columns := Suffix21121.fits)
  all_goals decide +kernel

def input22 : Chunk := ⟨8,
      wordBlock 15 39 0x9b393a42791943c5324b44a6c94f24a349480299286c936493a5295895173350a1495a92e225e44d8ca95a850d0bd250ccacc99aa50b4a8016362f246e9131b295b585ab592564cc2d⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h22 : AlphaIrreducible3Modes.m436.check models[1]! input22=true := by
  apply ModeRow.check_shared (columns := Suffix21121.fits)
  all_goals decide +kernel

def input23 : Chunk := ⟨10,
      wordBlock 15 37 0x16893692a40148929925b24b6b6132436494c92d926b24d922a032a2cd8c9ba34c649d3940d2843585908d0a8015ad2c6c5c493a4a81b52b6b0b563242368501286e544cc2d⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h23 : AlphaIrreducible3Modes.m436.check models[1]! input23=true := by
  apply ModeRow.check_shared (columns := Suffix21121.fits)
  all_goals decide +kernel

def input24 : Chunk := ⟨14,
      wordBlock 15 36 0x743370b2ed16632cda2e06ddadd42db95b76b711b6264c5ed98db37b5073a99b84758d5b84374c743d6a82dcd5c50d9a3983b31ad7324e991d44d11ba993744b1b26712⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h24 : AlphaIrreducible3Modes.m436.check models[1]! input24=true := by
  apply ModeRow.check_shared (columns := Suffix21121.fits)
  all_goals decide +kernel

def input25 : Chunk := ⟨15,
      wordBlock 15 35 0xe56ddadd5adb95b7692ed6e236c4c98bdb31b6676cda5719583ab8437320e98dd46511ea88b5322e316306ce9cc1d98d6b88074c943daa205500b9a5856f1406364⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h25 : AlphaIrreducible3Modes.m436.check models[1]! input25=true := by
  apply ModeRow.check_shared (columns := Suffix21121.fits)
  all_goals decide +kernel

def input26 : Chunk := ⟨17,
      wordBlock 15 39 0x156a6ed66362cda39bc9da4d489b95b7693016e2f6cc6d99db36966f67084ee86e6a60aea1eb447aa645c62c23d8a1b183668e60ecc2b5cc93a8977495102a64d500ba258c031b26712⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h26 : AlphaIrreducible3Modes.m436.check models[1]! input26=true := by
  apply ModeRow.check_shared (columns := Suffix21121.fits)
  all_goals decide +kernel

def input27 : Chunk := ⟨21,
      wordBlock 15 40 0x7156ed8ea3add95c63d9b39dadd5adbb5b899317b66d2cdece109d45d501c5099c5983ab0ab7106e641d46511ea88b5322e3160abc23d8c1b1b0671160ecc6b5c203a64a2375102e325cd2⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h27 : AlphaIrreducible3Modes.m436.check models[1]! input27=true := by
  apply ModeRow.check_shared (columns := Suffix21121.fits)
  all_goals decide +kernel

def input28 : Chunk := ⟨22,
      wordBlock 15 35 0xc0d9da4bb5ba95b72b6ed260f6c46d8bdb31b66d2cdecea2ea66d501b9a8e20e87adcd5c1578a1b1b0668ece22c2b5c40399277495326e6960adc2378c031b26689⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h28 : AlphaIrreducible3Modes.m436.check models[1]! input28=true := by
  apply ModeRow.check_shared (columns := Suffix21121.fits)
  all_goals decide +kernel

def input29 : Chunk := ⟨24,
      wordBlock 15 38 0x2e165da2c2b2e56dda4bb5ba35b50b6a44d5adb85b88db31b667673274476a80e3666356e10dc41ba63aa0b82af0af6360ce9cc1d98d6b8807324e991d44d076ba25856f1406364⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h29 : AlphaIrreducible3Modes.m436.check models[1]! input29=true := by
  apply ModeRow.check_shared (columns := Suffix21121.fits)
  all_goals decide +kernel

theorem span412 : AlphaIrreducible3Modes.m412.Ranked models[1]! AlphaPrefixes.p0 0 1 :=
  (ModeRow.Ranked.leaf (j:=0) (ids:=AlphaPrefixes.p0) input0 (by decide +kernel) h0)

theorem span416 : AlphaIrreducible3Modes.m416.Ranked models[1]! AlphaPrefixes.p0 0 1 :=
  (ModeRow.Ranked.leaf (j:=0) (ids:=AlphaPrefixes.p0) input1 (by decide +kernel) h1)

theorem span418 : AlphaIrreducible3Modes.m418.Ranked models[1]! AlphaPrefixes.p31 0 12 :=
  ((((ModeRow.Ranked.leaf (j:=0) (ids:=AlphaPrefixes.p31) input2 (by decide +kernel) h2).append ((ModeRow.Ranked.leaf (j:=1) (ids:=AlphaPrefixes.p31) input3 (by decide +kernel) h3).append (ModeRow.Ranked.leaf (j:=2) (ids:=AlphaPrefixes.p31) input4 (by decide +kernel) h4))).append ((ModeRow.Ranked.leaf (j:=3) (ids:=AlphaPrefixes.p31) input5 (by decide +kernel) h5).append ((ModeRow.Ranked.leaf (j:=4) (ids:=AlphaPrefixes.p31) input6 (by decide +kernel) h6).append (ModeRow.Ranked.leaf (j:=5) (ids:=AlphaPrefixes.p31) input7 (by decide +kernel) h7)))).append (((ModeRow.Ranked.leaf (j:=6) (ids:=AlphaPrefixes.p31) input8 (by decide +kernel) h8).append ((ModeRow.Ranked.leaf (j:=7) (ids:=AlphaPrefixes.p31) input9 (by decide +kernel) h9).append (ModeRow.Ranked.leaf (j:=8) (ids:=AlphaPrefixes.p31) input10 (by decide +kernel) h10))).append ((ModeRow.Ranked.leaf (j:=9) (ids:=AlphaPrefixes.p31) input11 (by decide +kernel) h11).append ((ModeRow.Ranked.leaf (j:=10) (ids:=AlphaPrefixes.p31) input12 (by decide +kernel) h12).append (ModeRow.Ranked.leaf (j:=11) (ids:=AlphaPrefixes.p31) input13 (by decide +kernel) h13)))))

theorem span420 : AlphaIrreducible3Modes.m420.Ranked models[1]! AlphaPrefixes.p0 0 1 :=
  (ModeRow.Ranked.leaf (j:=0) (ids:=AlphaPrefixes.p0) input14 (by decide +kernel) h14)

theorem span424 : AlphaIrreducible3Modes.m424.Ranked models[1]! AlphaPrefixes.p0 0 1 :=
  (ModeRow.Ranked.leaf (j:=0) (ids:=AlphaPrefixes.p0) input15 (by decide +kernel) h15)

theorem span426 : AlphaIrreducible3Modes.m426.Ranked models[1]! AlphaPrefixes.p0 0 1 :=
  (ModeRow.Ranked.leaf (j:=0) (ids:=AlphaPrefixes.p0) input16 (by decide +kernel) h16)

theorem span434 : AlphaIrreducible3Modes.m434.Ranked models[1]! AlphaPrefixes.p0 0 1 :=
  (ModeRow.Ranked.leaf (j:=0) (ids:=AlphaPrefixes.p0) input17 (by decide +kernel) h17)

theorem span436 : AlphaIrreducible3Modes.m436.Ranked models[1]! AlphaPrefixes.p31 0 12 :=
  ((((ModeRow.Ranked.leaf (j:=0) (ids:=AlphaPrefixes.p31) input18 (by decide +kernel) h18).append ((ModeRow.Ranked.leaf (j:=1) (ids:=AlphaPrefixes.p31) input19 (by decide +kernel) h19).append (ModeRow.Ranked.leaf (j:=2) (ids:=AlphaPrefixes.p31) input20 (by decide +kernel) h20))).append ((ModeRow.Ranked.leaf (j:=3) (ids:=AlphaPrefixes.p31) input21 (by decide +kernel) h21).append ((ModeRow.Ranked.leaf (j:=4) (ids:=AlphaPrefixes.p31) input22 (by decide +kernel) h22).append (ModeRow.Ranked.leaf (j:=5) (ids:=AlphaPrefixes.p31) input23 (by decide +kernel) h23)))).append (((ModeRow.Ranked.leaf (j:=6) (ids:=AlphaPrefixes.p31) input24 (by decide +kernel) h24).append ((ModeRow.Ranked.leaf (j:=7) (ids:=AlphaPrefixes.p31) input25 (by decide +kernel) h25).append (ModeRow.Ranked.leaf (j:=8) (ids:=AlphaPrefixes.p31) input26 (by decide +kernel) h26))).append ((ModeRow.Ranked.leaf (j:=9) (ids:=AlphaPrefixes.p31) input27 (by decide +kernel) h27).append ((ModeRow.Ranked.leaf (j:=10) (ids:=AlphaPrefixes.p31) input28 (by decide +kernel) h28).append (ModeRow.Ranked.leaf (j:=11) (ids:=AlphaPrefixes.p31) input29 (by decide +kernel) h29)))))


end Seven.GateBits.AlphaIrreducible3Rows0
