module

public import Draft.Core.GateRowsData.Suffix311111
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.BetaIrreducible25Modes
public import Draft.Core.GateRowsData.BetaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.BetaIrreducible25Rows42

def input0 : Chunk := ⟨220,
      wordBlock 18 60 0x5a10d69025a56d6c1d5b0a96c2d5b1116d4c5b571b02e6c2a5b1ad6e119b8816e649ba666ea05bb616ee89d033741d1d0767464dd8817644dd9927690dda6376991da8376a25da8b76e4de1ad7a10de9927a991ea8bac0bab076ad11ab4a9ad402b505af192d074b446ed443b5112dd11b744ae01db9476ec64bb40958435a069d883ad406e505 ++
      wordBlock 18 59 0x138354f415b905ac0d6b064ac696e42c4dc055644561195c1c57571b0366c689b1a56e919d84676871db1376d71e0ab786ade9aa7ad2deb597ae8eb1aaaf416bda5b511ad474b806ae01cb8466e1adb90b6eda5bb6a9362a4d8b936364d99936764dd25374e4dd99382a4e1193c2d4f5855632558d9567455c455749561cd5c4457591681d⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : BetaIrreducible25Modes.m1084.check models[3]! input0=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input1 : Chunk := ⟨221,
      wordBlock 18 60 0x55e4558405656d5c445759166ca59d25681b5a10d694a5b0716c2c5b1156d5c5b589b0ad6c6a5b1aa6e649ba646e999d033741d9d87376645d992769cdda8476a31db9176e51e08d786b5e8437a871ea647aa12b066ad102b445ad11ab4c9ad6a6bc64af34abda2b510ed444b5326dcd1b734ae48dbb1953d625610d674a6ee85d843b7352e445 ++
      wordBlock 18 51 0x1594a56579e02b4dbc5384555d2958465757166455a52d6daa6c0d9b8856e919d01b76119da1b76871db5b7a641ea1b7ae8ab075af686d01bb4352d446b51d2dc43b806ee0ccb910ee488b96b6ecadbb68aeda5bb6aaedad4d8b936364d9d9374a4dd9938464f1953d61559d1567655b455749⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : BetaIrreducible25Modes.m1084.check models[3]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input2 : Chunk := ⟨222,
      wordBlock 18 60 0x5606d58335640d5c445765168405a4096c2a5b0b56c446e205b8866e409b9926e991bba26ee91d033741d1d19376205d99276911da8476a25da8c76e4ddba3782b5e8457a201e9927a911ea647aa26b0f6ad0a6b440ad116b481ad2a6b505af196bda2b446ed4c9b540edc44b744edd94b846ee4c9bb33556315a069d993b8476e445b9336e505 ++
      wordBlock 18 46 0x4d995581e7407ab475b819137a24e11556d655e51662a5a40d6da25b6b1b0366c695d88676c4de1ab7a40deb947ae89eba3ac1d6b4f1af696d489b806ae1adb9232e503bb2b6edaa4d8a5362a4d8b936314d8d9382a4e1013c294f0b53c644f1953da2558c956d1⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : BetaIrreducible25Modes.m1084.check models[3]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input3 : Chunk := ⟨223,
      wordBlock 18 60 0x5606d5833571115d645990966ca5a10d69025a4696c1c5b0756c2c5b0b56c425b1116c625b5316d5c6c199b0766e205b8866e989ba646e999d033741d1d87376205da63769cdda7476a25e01d78235e0ad7a10de91a7a871ea447a991eb4cac0bab066ad102b446ad2a6b4c9af192bcd2b5112d4c9b7346e485b9326ec42bb32958437610ee4cd ++
      wordBlock 18 55 0x1db164e0c5662d5a0adba31780ade14baf2153712559115716561195d6359c09b0626e215ba467456dd8467686dda1c768d1db5b76d71e15c7a461eb4b7ad6eb0f5af2b6d01bb4346d116b447ad489b710edd10b9226ecad4d8a5362e4d8c536364d99936764dd3937664e11939024f0b53c42559c95674559d956d1⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : BetaIrreducible25Modes.m1084.check models[3]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input4 : Chunk := ⟨238,
      wordBlock 18 60 0x1610c58d11640c595b16648624418d906485196b4691a1a56c69928c8da32668caba3a818f2a63da294912528694bda5a1b968725a8196b465af19734662449a8666b4c9ad726c1a9b0726c2a9b0b26c8dac0bab066ac1dab0aead0a6b446ad206b505af192bd02b41dad11bb5112d481b7346dd12b744ee01db8336e48d1664e32869a872e4cd ++
      wordBlock 18 52 0xe3c632f5ac192e02bb819034f10d694388114e4c58d61952c68431a21469031a6aa3a318ed923b668ee8a3da594b5a5b4c96d6e5b5c96d925b93975926b4bac0aab0f5ad2b6b4cdad3c6bda5b435ad446b80b6e0adb90b6e443bb68aedaa0cbd833a20d2a434c90e408399214910527414bd85481⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : BetaIrreducible25Modes.m1084.check models[3]! input4=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input5 : Chunk := ⟨239,
      wordBlock 18 60 0x14e5058431634058d21656c599018e90648d19320654c196b468421a32868d28c91a32668f2b23cad8f34a5233948da52809686e5a1c968d25a8c9734a5d94989126a1b9ad726c8c9b2366cad9b34ab02eac1dab0f6ad102b445ad41abc64af196bd12b41d2d076b510ed444b5402dd12b7652e48dbb192ec65bb32aed0294a126a1caf18ae445 ++
      wordBlock 18 52 0xb90ac34f6b80ac33a50d114384616358654b1a10c69908ca163a648ed923b668ee9252d69698e5b5b96d725b63973425d649890a6b4bac1d6b116ad2b6bda5b435ad0f2b447ad506b710edda4b82b6e0cab86b6e443bb2b6edac0c91832f60cc1833a00ce9035a80d6b438420e348390214bc05364⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : BetaIrreducible25Modes.m1084.check models[3]! input5=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input6 : Chunk := ⟨240,
      wordBlock 18 60 0x18e9064851952465ad1a56232368ca0232ae8eb263b618f0a65236949125286968665a8396a125a8996a325ad196bc65c8497652624498a0262859aa126a899aa2e6c1d9b0b66c8d9b2b26cadac0bab0f6ad0a6b440ad116bc64af196d074b43c6d11bb5112d4c9b7192dcd1b8076e0cdb846ee48db9326ec6419336328698a12b501b5406e445 ++
      wordBlock 18 55 0x2521eb407ad486b82ac34f10e40458d61952c68851a40c694b8ca163a648ea1a3ba494b5a5a4496d6e5b6396e9262839ad666d94ac196b075ac2a6b0adac3d6b1adaf6b6d0d1b435ae02db82b6e1adb9232e503bb6b2edad0cbd833600ce8033a40d20434a90d58435a814bd853941552458831634459031656c5990⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : BetaIrreducible25Modes.m1084.check models[3]! input6=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input7 : Chunk := ⟨241,
      wordBlock 18 60 0x14e9054811634058d116644635c1921464c81a10869021a52869928c91a32668caba3a818eb263b618ee863c2d8f2b63cd294a1a52d494bc25a19968c65a8996b325ad496bd25d9498a166aca9ad726c8dac0bab066ac2bab0f6ad0a6b446b41dae01db9102e485b9326e4ccbb10aec62bb32aecd50d6a464cd8ca1a5cd49ab32bc62b7352e4cd ++
      wordBlock 18 49 0x32f50e3c4555c1611858861641a32f59487ad01e14c1858d618c0863a21a46069aa8ca163a869491a5b5c96e525cd09ae926da49b6aa6dacac3d6b485ad2b6b4f1af686d11eb511ad506b7442e02db82b6e42dbb6aaedac0cbd833060ce8834810e10838d20e408399214bc05394⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : BetaIrreducible25Modes.m1084.check models[3]! input7=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

theorem span1084 : BetaIrreducible25Modes.m1084.Ranked models[3]! BetaPrefixes.p331 84 92 :=
  ((((ModeRow.Ranked.leaf (j:=84) (ids:=BetaPrefixes.p331) input0 (by decide +kernel) h0).append (ModeRow.Ranked.leaf (j:=85) (ids:=BetaPrefixes.p331) input1 (by decide +kernel) h1)).append ((ModeRow.Ranked.leaf (j:=86) (ids:=BetaPrefixes.p331) input2 (by decide +kernel) h2).append (ModeRow.Ranked.leaf (j:=87) (ids:=BetaPrefixes.p331) input3 (by decide +kernel) h3))).append (((ModeRow.Ranked.leaf (j:=88) (ids:=BetaPrefixes.p331) input4 (by decide +kernel) h4).append (ModeRow.Ranked.leaf (j:=89) (ids:=BetaPrefixes.p331) input5 (by decide +kernel) h5)).append ((ModeRow.Ranked.leaf (j:=90) (ids:=BetaPrefixes.p331) input6 (by decide +kernel) h6).append (ModeRow.Ranked.leaf (j:=91) (ids:=BetaPrefixes.p331) input7 (by decide +kernel) h7))))


end Seven.GateBits.BetaIrreducible25Rows42
