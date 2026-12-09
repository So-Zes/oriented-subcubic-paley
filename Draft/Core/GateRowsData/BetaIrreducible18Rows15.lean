module

public import Draft.Core.GateRowsData.Suffix311111
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.BetaIrreducible18Modes
public import Draft.Core.GateRowsData.BetaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.BetaIrreducible18Rows15

def input0 : Chunk := ⟨238,
      wordBlock 18 60 0x15b4456f11640c595b1664862441941465ad1a408691a1a56e30ae8c8da32668caba33668ea063da294912528694bda548195b465a1c968d25a8196b465af19887262449aa266c8d9b2b6b02eac19ab076ac2bab266ad206b4a9ad326bc2aaf192d0f6b4912d843b7112dd12b8076e0cdb9236e902bb192eccdbb3545993193363286b9336e505 ++
      wordBlock 18 47 0x2d832af33434f10d41435a50eb24535c16bc45b9316e8c68431ab246b4b8cd9236f68f69650f69487256d696d325b5c96e4e5d6498336636499b266b4b9ad6eb4f1ad99abda5b435ad676b5b5ae02db90b6e81abb0b432460ca1832f60cd9035ad0e6483da214bd854c9⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : BetaIrreducible18Modes.m3268.check models[3]! input0=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input1 : Chunk := ⟨239,
      wordBlock 18 60 0xe10838d20e408539414e9058d016348595b166405d9418910648d196b468421a408691a1ad3232368c99a32808cbda33668f18a3cac8f2b63cd294912528094bda5a1c968d25a849734a5d949923666ca9a86e6b5c9b2b6b02eac19ab0f6ae10abc42af196bcd2af44ad843b7112dcd2b9236e6caba10aec45bb192528498a126a8cb41cee445 ++
      wordBlock 18 42 0xb80ac34850d68035a50dd983ba414c18550016e505ba41969469001ae9230ad8c3da36f68ed923da5952025b5c9823663649ad2e6b5badc1ab716af696d0d6b447ad676b5c5ae065ba32aec1cbb656edad0c91832f60cc1833a00ce9035ad⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : BetaIrreducible18Modes.m3268.check models[3]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input2 : Chunk := ⟨240,
      wordBlock 18 60 0x14bd8539415404554915bc459031644c595b166405d9418e9064c91952065ad8c0ba30ae8c8da32ae8d20634a98ea063ac98ed863cad948da5280968665a3196a0e5a8b97652601d9aa126a8b9b2366cad9b356b02eac3dab440ad116bc64af196d0f6b446ed4c9b640edc44b8076ec44bb192ec65bb336ecd58ca1a528498a12b501b9116e4cd ++
      wordBlock 18 51 0x2bccdb407834450d3c43ac916e505ba41969468831a40069031a46c69901ad2c6ba48dbda3ba4943da56d696d6e5b639833666c99ad66b075adc06b711ae102bda5af6b6d0d6b5b5ad6f6b6102e02db82b6e465b9226e5adb9b26ec2dbb6b032860cbd833a00ce9035010d52435ad0ed845284⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : BetaIrreducible18Modes.m3268.check models[3]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input3 : Chunk := ⟨241,
      wordBlock 18 60 0xe40839920e6a83ba114e5056f115e4458d018e90648519324674a1a10869021a52a30ae8c8da32668caba32f68ea063b618ee863cad8f34a3daa94a1a52d4952065a1996b465d94980766c1d9b0b66c8d9b356b02eac19ab076ac99ab429ad206b842af34ad076b8076e6caba10ae902bb18aeccdbb35464cd8ca1a5cd49ab32bc62b7352e4cd ++
      wordBlock 18 41 0x2d01e0d400524614a18530616b305b5c16e445b9416e9065001a46069aa8cd9250f69491a56d696d665b5c982b660cd98d92b4f1adbdab706b447ad6d6b5c5ad840b6342e642ba102ec2dbb2b432460c99832860cc1834810d6843842⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : BetaIrreducible18Modes.m3268.check models[3]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input4 : Chunk := ⟨242,
      wordBlock 18 60 0xe6483b610f68852f014bd854811540458831634859031656c64c81941465481952465ad19b2868421a408691a8c91a32668ca0234818d2a63a818ed863c2d8f18a528094bc25a1b96a265a8b9807662809aa266a8b9b0766c2d9b32a6cd2ac19ab076ad2a6b842af10abcd2b40ced11bb640edcd2b8076e440b9b2ae842bb18aecd2bb4145993 ++
      wordBlock 18 60 0x982ae615bb606ed833b82ac524616e4c5ba31969468831a40069181b6b630f68cd8236f68f69650f69491a52d695226568995b5a56f296d6e5b6396e4e602d9922666899ad666da2ad99ab6d6adbdabda5b406ed0d6b4c02d306b5226d6d2b5b5ad6f2b6342e42db9226e642b9c0ae840bb0b6eda50c91832f60cc1833600d40435ad0e1083902 ++
      wordBlock 18 5 0x2d31e8c0d630ce8c35a515b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : BetaIrreducible18Modes.m3268.check models[3]! input4=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input5 : Chunk := ⟨243,
      wordBlock 18 60 0x18e90654819d28694a8c8da32668ca0233668d2063a818eb263b618ee863da28f6aa524494a0252d49520656d1968725a3396a0e5a8b96bd2621c98912628099b2a6a1b9aa266a8b9b0726ccc9b34ab02eac19ab076ac91ab4a9ad402bdaab446ed244b53c6d843b640edc44b846ee6cabb112eccabb332ecd20cd9852f4973526accad406dcd4 ++
      wordBlock 18 55 0x2508b9456e60abb80aee0ab0d40036f10de845b9116e5068431a20c69031a46069aa1ae906d4a1b6aa33648d8da5b5c98d926b5b9b6aab4f1adbc6b8d2b4c02d873b634ae01bb9462e843ba32ae903bb072edac0c91834810d40435a10e34839920e6a83b610ee845244153c455011552456f115e4459031644c595b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : BetaIrreducible18Modes.m3268.check models[3]! input5=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input6 : Chunk := ⟨244,
      wordBlock 18 60 0x15b4456f115e4459031891063a41921465ad19b28674a1a408691a1a5286b4c8ca023ac98ed863ba1940ce528095b465a1b96a325ac996bc65af49923666ca9a86e6a849ad726c1a9b2166c8d9b352b440ad116b5a9af0aabc65af68ad033b446ed274b5326d903b7112dd12b8076e48db9326ec65bb32852f41664e5284973526284b7352e445 ++
      wordBlock 18 40 0xd11434850d3c435050dbc43da516e505ba3196946ba48caa236f196d665b5c9823660ad98d92b075ad3c6b6f1ae102b8d2b406ed840b634ae02db86b6ec2dbb6b435490d6a038d20e40839920ed843ba114a1052d414e905549⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : BetaIrreducible18Modes.m3268.check models[3]! input6=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input7 : Chunk := ⟨245,
      wordBlock 18 60 0x14bc0539414e9054811540458831640c59131656c59901765063a41923465481952465ad1a10869021a468695b8c91a32668ca023a818ed863c628f2b65244949d2528096a0e5a8496a2e5c8497652648d99b2a6a8b9b2b6b066ac1dab4a9ae10abc42af196bcd2b41dad113b7112dcd2b744ae48db9b2ae842ba40aec45bb192528498a12e445 ++
      wordBlock 18 44 0x8c6945b9416e9065a51a4006ba48c2b630f68cd823ba48f69650f695b5a5b5b96d8e608d9ad666d95ac33ab6d6adbdabda5b435ad6d6b5bcad716b6102d8d0b8196e1adba102e8cabb23432460c99832f60cc1834810d40435610d6a035ad0e10838d2⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : BetaIrreducible18Modes.m3268.check models[3]! input7=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

theorem span3268 : BetaIrreducible18Modes.m3268.Ranked models[3]! BetaPrefixes.p331 88 96 :=
  ((((ModeRow.Ranked.leaf (j:=88) (ids:=BetaPrefixes.p331) input0 (by decide +kernel) h0).append (ModeRow.Ranked.leaf (j:=89) (ids:=BetaPrefixes.p331) input1 (by decide +kernel) h1)).append ((ModeRow.Ranked.leaf (j:=90) (ids:=BetaPrefixes.p331) input2 (by decide +kernel) h2).append (ModeRow.Ranked.leaf (j:=91) (ids:=BetaPrefixes.p331) input3 (by decide +kernel) h3))).append (((ModeRow.Ranked.leaf (j:=92) (ids:=BetaPrefixes.p331) input4 (by decide +kernel) h4).append (ModeRow.Ranked.leaf (j:=93) (ids:=BetaPrefixes.p331) input5 (by decide +kernel) h5)).append ((ModeRow.Ranked.leaf (j:=94) (ids:=BetaPrefixes.p331) input6 (by decide +kernel) h6).append (ModeRow.Ranked.leaf (j:=95) (ids:=BetaPrefixes.p331) input7 (by decide +kernel) h7))))


end Seven.GateBits.BetaIrreducible18Rows15
