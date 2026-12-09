module

public import Draft.Core.GateRowsData.Suffix011111
public import Draft.Core.GateRowsData.Suffix011112
public import Draft.Core.GateRowsData.Suffix011121
public import Draft.Core.GateRowsData.Suffix011211
public import Draft.Core.GateRowsData.Suffix012111
public import Draft.Core.GateRowsData.Suffix01212
public import Draft.Core.GateRowsData.Suffix01221
public import Draft.Core.GateRowsData.Suffix02211
public import Draft.Core.GateRowsData.Suffix111111
public import Draft.Core.GateRowsData.prism1RevModes
public import Draft.Core.GateBlockSpan

@[expose] public section

/-! # Checked boundary blocks for the prism1Rev elementary gate -/

namespace Seven.GateBits.prism1RevRows1

def input0 : Chunk := ⟨0,
      wordBlock 18 60 0x8c2d230e28c3a654ce983a666a0a217a88e9a5b8296f5a5c16a708aa3a6b2f2ae2d6b8e9ae3d6b995b090ec2c5b0caec650b8b8ae32bb9943052bc15d308b5c55d31aa0ca4172946ce5473b08d140f4543d297b4a86d2d1b4b5ed517b5503d54383ace0ebc85d591758c679519eb0cd03386b11a4654565944678e5626858c3cab8ceb0c0f5563 ++
      wordBlock 18 3 0x2057485a8226b5⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified0 : prism1RevModes.m8868.check models[11]! input0 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input1 : Chunk := ⟨1,
      wordBlock 18 60 0x6b1adaca077181e25578a8de39a791b216a0883a6266c89a82274c8c0ca30348c632509999a828332a5cd6a708ae3a6b90eae446c255b0b56c315b1c42e2e2b99b30899c55d31aa0c6ccb28e9ca43b3951cea233b32d2a235423d5233550ed6264881e220d4cd1038689022b408d51a6054531ac8878e8a041e810ae26888c346b8d1d2c43554c ++
      wordBlock 18 1 0x13a50⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified1 : prism1RevModes.m8868.check models[11]! input1 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input2 : Chunk := ⟨0,
      wordBlock 18 41 0x266e954532042bb0c0f2885d5533556319ba4c19a33668d19a40dd1117446dd1317460e6994a367281c39a75631dca078955e2a0883a626e99838a60e999a8288e9aa3a6b855ae43ac255b1942e650c15d32908ca43b2b08ce547550e⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified2 : prism1RevModes.m849.check models[11]! input2 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011111.fits (by decide +kernel)

def input3 : Chunk := ⟨0,
      wordBlock 18 60 0x816b2278589eb2318c8d33a60e999a82832ba23a696f4a5bd69705a611aa8e9ae422b90eae656c243b0942c2c5b0e56c650b8b8ae32bc14af0574c25671574ca4172929ca51b38b5ce5473b08d150f4a50d297b4ac6d2c0f4b43d2d7b545ed533b59590eb385d591758c679519eb0cd03386b11a4654565944678e5626858c3cab8ceca2175563 ++
      wordBlock 18 3 0x1a285812d60574⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified3 : prism1RevModes.m7410.check models[11]! input3 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input4 : Chunk := ⟨1,
      wordBlock 18 60 0x78a8de46c81266049e8508e16a089e32308c8d03a50999507a54239838a60e999a8296e0a5cd6a66ca9c22b855ae43ab935b0856c255b0b56c310b0c56c39ab8b8ae66cc55d32888ca23b290eca53b3951cea233b32d2a7b4b51d527b54a3d543b589922078883533440e1a2408ad023546981514c6b221e3a2810ae26888c346b8d1d2c43554c ++
      wordBlock 18 2 0x6b631e26c⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified4 : prism1RevModes.m7410.check models[11]! input4 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input5 : Chunk := ⟨0,
      wordBlock 18 57 0x226b589bb230e9983a666a0a0cae885ea23a696c6a5b8296f4a5bd69846a9c22a8e9ae156b8f5ae422c255b097ac2c5b0c16c650b8b8ae32bb9943052bc15d308b5c55d31aa0ca21b2905ca4a72b08ce2d73951d2a1b4b03d2d0f4b51d2d6b555e0eb385d591758c679519eb0cd03386b11a4654565944678e5626858c3cab8ce⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified5 : prism1RevModes.m3036.check models[11]! input5 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input6 : Chunk := ⟨1,
      wordBlock 18 57 0x195a377281e46c8126620e989832268c8c23260d19838a661599a828332a5ccaa66caa3a6b855ae3a6b932b0956c2d5b0c56c332b1c42e2e2b99b2e710c6a83288eca43b3951cec433b32d2a674b08d528f550ed55d3589922078883533440e1a2408ad023546981514c6b221e3a28107a042b89a2230d1a5982b8d1d2c43554c⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified6 : prism1RevModes.m3036.check models[11]! input6 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input7 : Chunk := ⟨0,
      wordBlock 18 58 0x78e8ab8d1d5530d19a4c5d2b855b0956c650b8b8b1574ca43b2b08ce54754a3d54386763330791a3565689ac46898ae9703b0b47294cd2a14a98c2c421435158141635161669d59a8538a50a0b8ba739740ed443b740ee305ce2176305d9a19b8866e919d44899a33669037446dd194a06b631e2a0813a626e9a5b8ab908d2d475508⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified7 : prism1RevModes.m1578.check models[11]! input7 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011112.fits (by decide +kernel)

def input8 : Chunk := ⟨0,
      wordBlock 18 60 0x6b10dad836b6adc39a75179e3ab812d204f489b222ce99838a66a0a0cae885ea5b1696f5a5c16a708ae156b8f5b0b16c2f2b0caec650b8b8ae32bb9943052bc15d308b5c256728b5ca4a72b08ce2d73951cec234543d2a1b4b5ed543b55430eb383af2175645d6319e5467ac3340ce1ac46919515965119e39589a1630f2ae33ac303ca2175563 ++
      wordBlock 18 3 0x1839a651799583⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified8 : prism1RevModes.m2550.check models[11]! input8 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input9 : Chunk := ⟨1,
      wordBlock 18 59 0x14a506528dcc9975631dc6077265e25578e69e46c8508e16a0898d62c2b8c2323a889426654239838a661599a828332a99b2b8e9ae446c255b0b56c315b3346e2e2b99b2e710c2267288eca43b3951ceccb4a88d2a7b54a3d55d3589922078883533440e1a2408ad023546981514c6b221e3a28107a042b89a2230d1a5982b8d1d2c43554c⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified9 : prism1RevModes.m2550.check models[11]! input9 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input10 : Chunk := ⟨0,
      wordBlock 18 60 0x6a615ac436b215ad856b6addca078941e3ab812d204b58c2d230f48d33a54ce983a666a0a0bca832ba217a9646a5bd296f5a5c16a708aa33ab908b096ac305b8b8ae32bb9943052bc15d308b5c55d32886ca4a72b08ce2d73951d2a1b4b5ed52803ace0ebc85d591758c679519eb0cd03386b11a4654565944678e5626858c3cab8ceb0c0f5563 ++
      wordBlock 18 2 0x4c5d1845e⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified10 : prism1RevModes.m1092.check models[11]! input10 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input11 : Chunk := ⟨1,
      wordBlock 18 55 0x194a36b1b1e26b789b1e2a3791b2049985a8226e98c2323a0e8ea22541e9508e60e99985666a0a5ccaa708aa3a6b132ae43ac255b0c42c315b3346e66cc22671b32c9d332888ca23b290ececcb5099d528f550ed6264881e220d4cd1038689022b408d51a6054531ac8878e8a041e89a2230d1a5982b8d1d2c43554c⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified11 : prism1RevModes.m1092.check models[11]! input11 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input12 : Chunk := ⟨0,
      wordBlock 18 60 0x810ae30d1ae33ab8d1b0c0f2885d558c3b741766866e930668cd9a46dd19ca07895620e989ba696e0b19432b08d528c077402e6ad2e2daa80177406b88278c0b3a44b9a13544ad082c630d18c34668dd084c54531744e9414a5058545839a70e69cc5075631dca085a8250e29838a60e999a8288e9a9c22e2e2b99430574c55d31aa0ce5473b08 ++
      wordBlock 18 7 0x1dd9ab9ba73b7438689023554531e395⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified12 : prism1RevModes.m930.check models[11]! input12 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011121.fits (by decide +kernel)

def input13 : Chunk := ⟨0,
      wordBlock 18 48 0x5697993857b182242b8d85636358dad69303a4ccab710b231ac8d1c94af2543c95334885d22675a880d9405b881b281019a64a8d939ab2156c8e9c9438c19a445d220e90ddd0378c16b885b9a1b3a46d5120669017469631ec507b28200e9a4b8ab650adc234951d6a835b08⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified13 : prism1RevModes.m8814.check models[11]! input13 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011211.fits (by decide +kernel)

def input14 : Chunk := ⟨0,
      wordBlock 18 44 0x3b0ad006c448d5136356979938564e8a0099890ae24ce8dad69332b217ac8c6b23472543c95334885d2264378864a8192a3893a6c855c943b2b080ddd0378c16b885b9a1b3a46d5120669017469631ec507b28200e9a4b8ab650adc234951d6a835b08⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified14 : prism1RevModes.m7356.check models[11]! input14 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011211.fits (by decide +kernel)

def input15 : Chunk := ⟨0,
      wordBlock 18 45 0x3290ed528f550e206b0c81e3b08d1235568399385691b200f2890ae24c68d8569303a4ccac85ed221592a364e6a24e9b2156c8e91ab88c19a445d220e90ddd0378c16b885b9a1b3a46d5120669017469631ec507b28200e9a4b8ab650adc234951d6a835b08⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified15 : prism1RevModes.m2982.check models[11]! input15 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011211.fits (by decide +kernel)

def input16 : Chunk := ⟨0,
      wordBlock 18 45 0x113635687992b564e89a46c80266242b8933a36358da2236b5b217ac8c6b2347252bc950f254cd2217489916e2080e93b3a55b9a64a8e0174b2157250e445d037740de305ae21b3a46d5120669017469631ec507b28200e9a4b8ab650adc234951d6a835b08⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified16 : prism1RevModes.m6870.check models[11]! input16 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011211.fits (by decide +kernel)

def input17 : Chunk := ⟨0,
      wordBlock 18 46 0x568395a5e64a15a46c8903a24c68933a36158d8d636b5a4c0e9332b211b252bc950f4885d2264818c3b421015164a8d939a8038a36a0b2156c8e9c9438c19a883a4377416b885b9a1b3a46d5120669017469631ec507b28200e9a4b8ab650adc234951d6a835b08⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified17 : prism1RevModes.m2496.check models[11]! input17 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011211.fits (by decide +kernel)

def input18 : Chunk := ⟨0,
      wordBlock 18 49 0x11363568795a5e64e89a46c890ae24ce8d8d636b5a4ccac85eb231ac8d1c94af2543d22174899203a4ece94066992a3805d23774b2157250e0f544578c1ab8911746728220e90ddd0378c16b885b9a1b3a46d5120669017469631ec507b28200e9a4b8ab650adc234951d6a835b08⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified18 : prism1RevModes.m6708.check models[11]! input18 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011211.fits (by decide +kernel)

def input19 : Chunk := ⟨0,
      wordBlock 18 45 0xc81e3b0ad1223448d55a1e5697a0099803ca240e890ae24ce8dad69303a4ccac85eb231b2543d221748990de205b8c44dd192a3893a6c855c94383d5115e319ca0883a437740de305ae216e686ce91b544819a405d1a58c7b28200e9a4b8ab650d25475b08⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified19 : prism1RevModes.m876.check models[11]! input19 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011211.fits (by decide +kernel)

def input20 : Chunk := ⟨0,
      wordBlock 18 40 0x4488d5a1e569795a6064e1593a28026600f28903a24ce8d8d636888dad69303b217b2543c95334885d2264375064a8ec855c9438c19a0ddd05b9a1b3a46d5120669017469631ec507b28200e9a4b8ab650adc234951d6a835b08⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified20 : prism1RevModes.m390.check models[11]! input20 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011211.fits (by decide +kernel)

def input21 : Chunk := ⟨0,
      wordBlock 18 42 0x21679097565679a98e78145e0a280bae94e3ac146b10cb0baf2975d0d5750a2d44303b500edc85d881766466e019bb0cd9946dc994a36b621e25589bb296e0ae43ac255ca43b4b50d528c3b8e1738c675522679037578a8a04ebae147550c⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified21 : prism1RevModes.m2478.check models[11]! input21 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix012111.fits (by decide +kernel)

def input22 : Chunk := ⟨0,
      wordBlock 18 48 0x65619ac69a5cd2c2c3ca5174a9a05dd42ceb12e78898e2a639035550d55859e7567a04e38538e82ebb0baf0975c6a8b2975ce5d43b500edc83b88173805d881766466e019bb0675022665037246dc994a36b621e255813b296e0b0957290ed2d40899e40dd5e2a2813af550c⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified22 : prism1RevModes.m2316.check models[11]! input22 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix012111.fits (by decide +kernel)

def input23 : Chunk := ⟨0,
      wordBlock 18 43 0xcc1046881958689822c2c3ca514b10c58145859e9428a82ebb8baf09750ee205ce01766466e019bb0675022664cd9940dc91b726528dad887895604ec89bb296e0ae43ac255ca43b4b50d528c3b8e1738c675522679037578a8a04ebae147550c⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified23 : prism1RevModes.m858.check models[11]! input23 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix012111.fits (by decide +kernel)

def input24 : Chunk := ⟨0,
      wordBlock 18 39 0x1d59e7814650a2ac146b10cb3146e2ebc6a8b270cce5d750a2d44303b500edc85d881766466ec19d40cd9946dc994a36b621e25589bb296e0ae43ac255ca43b4b50d528c3b8e1738c675522679037578a8a04ebae147550c⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified24 : prism1RevModes.m372.check models[11]! input24 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix012111.fits (by decide +kernel)

def input25 : Chunk := ⟨0,
      wordBlock 18 26 0xb0957290ed2d400ceb2a638d10c50d55605158d55859e7314614e39828aa70cb8baf0975c6a883b8e1738c675522679037578a8a04ebae147550c⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified25 : prism1RevModes.m210.check models[11]! input25 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix01212.fits (by decide +kernel)

def input26 : Chunk := ⟨0,
      wordBlock 18 18 0x7b282b650ae147550cd6c20377516e786ceb32679137564a89a58e7b14624eba4b8eb70cd25575aa2⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified26 : prism1RevModes.m2262.check models[11]! input26 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix01221.fits (by decide +kernel)

def input27 : Chunk := ⟨0,
      wordBlock 18 21 0x819a405d1a58c7b28200e9a4b8ab708d25475b080ddd46ceb32679137564a89a58e7b14624eba4b8eb70cd25575aa2⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified27 : prism1RevModes.m318.check models[11]! input27 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix01221.fits (by decide +kernel)

def input28 : Chunk := ⟨0,
      wordBlock 18 21 0x899e40dd5a58c7b28200e9a4b8ab708d25475b080ddd45b9e1b3acc99e44dd592a26963a24ebb2147250cd25575aa2⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified28 : prism1RevModes.m156.check models[11]! input28 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix01221.fits (by decide +kernel)

def input29 : Chunk := ⟨0,
      wordBlock 18 26 0x79a8228ce8e05638b5a6982cb100c544318c14388518c18388615138c88e32355131544e69921a78c79a563891a6b8aba48ae93b4c90d35475d23⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified29 : prism1RevModes.m3408.check models[11]! input29 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix02211.fits (by decide +kernel)

def groups : List ChunkGroup := [⟨prism1RevModes.m8868,[input0]⟩,⟨prism1RevModes.m8868,[input1]⟩,⟨prism1RevModes.m849,[input2]⟩,⟨prism1RevModes.m7410,[input3]⟩,⟨prism1RevModes.m7410,[input4]⟩,⟨prism1RevModes.m3036,[input5]⟩,⟨prism1RevModes.m3036,[input6]⟩,⟨prism1RevModes.m1578,[input7]⟩,⟨prism1RevModes.m2550,[input8]⟩,⟨prism1RevModes.m2550,[input9]⟩,⟨prism1RevModes.m1092,[input10]⟩,⟨prism1RevModes.m1092,[input11]⟩,⟨prism1RevModes.m930,[input12]⟩,⟨prism1RevModes.m8814,[input13]⟩,⟨prism1RevModes.m7356,[input14]⟩,⟨prism1RevModes.m2982,[input15]⟩,⟨prism1RevModes.m6870,[input16]⟩,⟨prism1RevModes.m2496,[input17]⟩,⟨prism1RevModes.m6708,[input18]⟩,⟨prism1RevModes.m876,[input19]⟩,⟨prism1RevModes.m390,[input20]⟩,⟨prism1RevModes.m2478,[input21]⟩,⟨prism1RevModes.m2316,[input22]⟩,⟨prism1RevModes.m858,[input23]⟩,⟨prism1RevModes.m372,[input24]⟩,⟨prism1RevModes.m210,[input25]⟩,⟨prism1RevModes.m2262,[input26]⟩,⟨prism1RevModes.m318,[input27]⟩,⟨prism1RevModes.m156,[input28]⟩,⟨prism1RevModes.m3408,[input29]⟩]

theorem checked : groups.all (fun g => g.check models[11]!) = true := by
  simp [groups,ChunkGroup.check,verified0,verified1,verified2,verified3,verified4,verified5,verified6,verified7,verified8,verified9,verified10,verified11,verified12,verified13,verified14,verified15,verified16,verified17,verified18,verified19,verified20,verified21,verified22,verified23,verified24,verified25,verified26,verified27,verified28,verified29]

theorem span8868 : prism1RevModes.m8868.Span models[11]! 0 2 :=
  ((ModeRow.Span.leaf input0 verified0).append (ModeRow.Span.leaf input1 verified1))

theorem span849 : prism1RevModes.m849.Span models[11]! 0 1 :=
  (ModeRow.Span.leaf input2 verified2)

theorem span7410 : prism1RevModes.m7410.Span models[11]! 0 2 :=
  ((ModeRow.Span.leaf input3 verified3).append (ModeRow.Span.leaf input4 verified4))

theorem span3036 : prism1RevModes.m3036.Span models[11]! 0 2 :=
  ((ModeRow.Span.leaf input5 verified5).append (ModeRow.Span.leaf input6 verified6))

theorem span1578 : prism1RevModes.m1578.Span models[11]! 0 1 :=
  (ModeRow.Span.leaf input7 verified7)

theorem span2550 : prism1RevModes.m2550.Span models[11]! 0 2 :=
  ((ModeRow.Span.leaf input8 verified8).append (ModeRow.Span.leaf input9 verified9))

theorem span1092 : prism1RevModes.m1092.Span models[11]! 0 2 :=
  ((ModeRow.Span.leaf input10 verified10).append (ModeRow.Span.leaf input11 verified11))

theorem span930 : prism1RevModes.m930.Span models[11]! 0 1 :=
  (ModeRow.Span.leaf input12 verified12)

theorem span8814 : prism1RevModes.m8814.Span models[11]! 0 1 :=
  (ModeRow.Span.leaf input13 verified13)

theorem span7356 : prism1RevModes.m7356.Span models[11]! 0 1 :=
  (ModeRow.Span.leaf input14 verified14)

theorem span2982 : prism1RevModes.m2982.Span models[11]! 0 1 :=
  (ModeRow.Span.leaf input15 verified15)

theorem span6870 : prism1RevModes.m6870.Span models[11]! 0 1 :=
  (ModeRow.Span.leaf input16 verified16)

theorem span2496 : prism1RevModes.m2496.Span models[11]! 0 1 :=
  (ModeRow.Span.leaf input17 verified17)

theorem span6708 : prism1RevModes.m6708.Span models[11]! 0 1 :=
  (ModeRow.Span.leaf input18 verified18)

theorem span876 : prism1RevModes.m876.Span models[11]! 0 1 :=
  (ModeRow.Span.leaf input19 verified19)

theorem span390 : prism1RevModes.m390.Span models[11]! 0 1 :=
  (ModeRow.Span.leaf input20 verified20)

theorem span2478 : prism1RevModes.m2478.Span models[11]! 0 1 :=
  (ModeRow.Span.leaf input21 verified21)

theorem span2316 : prism1RevModes.m2316.Span models[11]! 0 1 :=
  (ModeRow.Span.leaf input22 verified22)

theorem span858 : prism1RevModes.m858.Span models[11]! 0 1 :=
  (ModeRow.Span.leaf input23 verified23)

theorem span372 : prism1RevModes.m372.Span models[11]! 0 1 :=
  (ModeRow.Span.leaf input24 verified24)

theorem span210 : prism1RevModes.m210.Span models[11]! 0 1 :=
  (ModeRow.Span.leaf input25 verified25)

theorem span2262 : prism1RevModes.m2262.Span models[11]! 0 1 :=
  (ModeRow.Span.leaf input26 verified26)

theorem span318 : prism1RevModes.m318.Span models[11]! 0 1 :=
  (ModeRow.Span.leaf input27 verified27)

theorem span156 : prism1RevModes.m156.Span models[11]! 0 1 :=
  (ModeRow.Span.leaf input28 verified28)

theorem span3408 : prism1RevModes.m3408.Span models[11]! 0 1 :=
  (ModeRow.Span.leaf input29 verified29)

end Seven.GateBits.prism1RevRows1
