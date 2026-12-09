module

public import Draft.Core.GateRowsData.Suffix311111
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.BetaIrreducible25Modes
public import Draft.Core.GateRowsData.BetaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.BetaIrreducible25Rows43

def input0 : Chunk := ⟨242,
      wordBlock 18 60 0xc91832660cbd833060cd8033a20d20435610e10838d20e40852f01552458831634058d21640c595b195206549196b468421a32869021a560695b8c91a32668ca023a818ed863c2d8f2a6528094bc25a1b96a265a8b9734a62809a86a6a899aa2e6aca9b0aa6cd2ac1dab446ad416d076b446edd11b8076e11bb9322ec42bb3285993ad406bc62 ++
      wordBlock 18 60 0xac0d6b111b82ac33a50d69438460e404524614c1858d616444594b18e88654b1a20c69001a40c69591a6aa33a28e98a3ba28f5863da59491a52d694bca5b5b96e4e5c83973425d939886a62409890a62839ab226b59ac2a6b0d6ac3cab42daf182bd15af696d01bb435ad111b447ad446b5226d506b80b6e0cab8466e41db90b6e489bb696edaa ++
      wordBlock 18 6 0xd3d85846163285906195863235⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : BetaIrreducible25Modes.m1084.check models[3]! input0=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input1 : Chunk := ⟨243,
      wordBlock 18 60 0x1640c59131656c599119520654c1a32868d21a52869581a64a322e8c8da32468ea063b618ee863cd28f68a523694a0252839686e5a1c96a065a8b96b325af4973465d9498872624498a026a8b9b0b26cca9b332b02eac19ab076ad11ab4c9ad402bc64af68ad076b444ed11bb5112d4c9b5402e11bbb328336614bd25cd49a872b501b5406dcd4 ++
      wordBlock 18 53 0x2e42b18eaa6243b80aee0abb922eed030d3c438460e404654b1a10c69001a40c69181a6aa3af18ed8a3b668f2a23d618f686524696d725c8398a0e6da29b6aab0a9ac6a6b4a8af406bda1b406ed446b832ae0ccb9222e503bb6aaedac0c91833600ce8834810d68439920e6a85394153c455491610c5883⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : BetaIrreducible25Modes.m1084.check models[3]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input2 : Chunk := ⟨244,
      wordBlock 18 60 0x1923465ad1a34869021a468694a8ca023ac98ed863ba18f0b63d628f68a52339491252809686e5a3396a125ad196bc65af4972125d949891262809a86a6aca9ad726c1d9b0aa6c8dad102b445ad326b505af196d033b41d2d11bb5326d503b7112dc64b744add13b8076e11bb9236e4c9b9332ec44bb332ed1d1664e5284973526a8cb7352e445 ++
      wordBlock 18 51 0x38450e21438f10e41465abad1d6e02b0ce9434850d3c453031620068851a40c69aa8ca163af18ee8a3d618f6865b5c9764eb075ad2a2b4f1af686d01bb4352d470b806ae02db82b6e0cab90b6e503bb6a833a00ce8835490d58435a80d6b438d20e408399214e5055491640c59901664863a4⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : BetaIrreducible25Modes.m1084.check models[3]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input3 : Chunk := ⟨245,
      wordBlock 18 60 0xe10838d214bc053941552458831634058d21640c595b1664063a41923465481952465ad1a10869021a56232468c99a32808ea063a898ed863ca98f2b23cad8f34a527496a0e5a8496a265a8b972125d94989126a849aa2e6aca9b2126c8d9b2b66cd2ac19ab0f6ad116b506af192bc65b41d2d11bb5112dc64b744ee11bb9236ec4294a12d501 ++
      wordBlock 18 47 0x2e48b0ce9438460e40458d61952c69038ca163a649491a5a7496d6e5b639720e62429891662839ae926d94ac1d6b0d6ad33abc60b435ad0f2b447ad446b5226d4f0b7342e065b82b6e0cab8466e489bb2b2ecad0c91832f60cc1833a00ce9034810d52435610d6a035ad⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : BetaIrreducible25Modes.m1084.check models[3]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input4 : Chunk := ⟨246,
      wordBlock 18 60 0x1620c58d11640c59131656c599218e9064851952068ca1a348694a1a56069928c8ba32368caba3a818ed863ba18f58a3da294a02528394a1a52d4968665a3196a0e5ac996b325ad49765262809aa2e6ac99b0766c2d9b2b66ccaac0bab0aeac3dab429ad402bcd2b43d2d11bb734ae01db846ee485b9326eccd0d6a464cd8ca1a5cd49ab32dcd4 ++
      wordBlock 18 52 0xb507832f58c8d6521e9687ad01eb521834f10e404530314d8c58d61952c68851a40e32858ea1a3cd594b5a5ba49720e62839b6aa6dacac0b6b0f2ac3d6b485ad3c6bcd5af406bda1b4346d4f4b80b6e0adb8332e42db940eedaa0cbd833600cd8833a20ce9035490d58435a10e64852f614e505549⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : BetaIrreducible25Modes.m1084.check models[3]! input4=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input5 : Chunk := ⟨247,
      wordBlock 18 60 0xce8833a40d52435610d6b438420e348399214e5054f11634058d21640c599118e9064c8196b468421a348691a1a52a32468c99a3b618ee863cd28f58a52d494bc25a1b96b265acc973465d949a86a6a1b9ab2a6b5c9b0766c2a9b0b66cca9b332b066ac1dab446ad326b505b41dad0f1b446ed503b734aec42bb18aeccc973526accb7352e505 ++
      wordBlock 18 51 0x555c1611865ab1a6ae3235ac0d6e02b0ce9434460d3c438400e118524614c1858d61969468401a40c69aa8f586524696d665b5c973425d649764e62429ab226ad49ae926da49b6b2b116ad0b6bc60af416bd15af686bda5b406ed446b51c2d506b7342e0cab90b6e503bb6a832460cbd83306⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : BetaIrreducible25Modes.m1084.check models[3]! input5=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input6 : Chunk := ⟨248,
      wordBlock 18 60 0xbb6b432460cd8034810d52435ad0e40839921491052741520455491620c59031664865491953065ad1a46869581a64a32368c99a32808ea063b618f2a652369491252839686e5a1c96a265a8b98872624498a026a899aa2e6b4c9b0aa6c2cac1dab446ad402b505af192d076b446ed444b7192e01dbb192ed121664e5234ad406d073b8476e505 ++
      wordBlock 18 57 0x34760e4163235975726a439b22e6cabac0d6b064ac696e064b82ac33a50e11839011491853931952c65a51a10c69001a40c694b1a6aa3a648ed9a3ba28f5863da5948ca524696d725b6496e4e5c1c9764a62839a9126b5b9b64a6da5ac0aab02daf446bd15af696d111b511ad489b806ae02db9076e42db9222e489bb696edaa⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : BetaIrreducible25Modes.m1084.check models[3]! input6=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input7 : Chunk := ⟨249,
      wordBlock 18 60 0xd6b4399214e5055491610c58d11656c599018e90648d1953065ad1a32869928c8da3b618ee863cad8f34a3d6294a025a1b968725a3396a125a8c96b525af196bd25c849734a5d9498a026a1b9b0726c2c9b236b02eac19ab076ad116b4c9af192bc65af68ad074b43c6d443b5326dc44b7346e48dbb196ecca14bd0695a94a126284b7352e445 ++
      wordBlock 18 44 0xb90ac38850e3c65c1bb7642e02b0d3c438f21952c68431a21469aa8ca163b669491a5b5b96d725b639ad2e6da29b6aab075ac3c6b1adaf686bda5af6b6d0d4b511adc43b8236e0adb832ae1adb910ee488bb2b6edaa0c91833a00ce9035490d68435a8⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : BetaIrreducible25Modes.m1084.check models[3]! input7=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

theorem span1084 : BetaIrreducible25Modes.m1084.Ranked models[3]! BetaPrefixes.p331 92 100 :=
  ((((ModeRow.Ranked.leaf (j:=92) (ids:=BetaPrefixes.p331) input0 (by decide +kernel) h0).append (ModeRow.Ranked.leaf (j:=93) (ids:=BetaPrefixes.p331) input1 (by decide +kernel) h1)).append ((ModeRow.Ranked.leaf (j:=94) (ids:=BetaPrefixes.p331) input2 (by decide +kernel) h2).append (ModeRow.Ranked.leaf (j:=95) (ids:=BetaPrefixes.p331) input3 (by decide +kernel) h3))).append (((ModeRow.Ranked.leaf (j:=96) (ids:=BetaPrefixes.p331) input4 (by decide +kernel) h4).append (ModeRow.Ranked.leaf (j:=97) (ids:=BetaPrefixes.p331) input5 (by decide +kernel) h5)).append ((ModeRow.Ranked.leaf (j:=98) (ids:=BetaPrefixes.p331) input6 (by decide +kernel) h6).append (ModeRow.Ranked.leaf (j:=99) (ids:=BetaPrefixes.p331) input7 (by decide +kernel) h7))))


end Seven.GateBits.BetaIrreducible25Rows43
