module

public import Draft.Core.GateRowsData.Suffix21122
public import Draft.Core.GateRowsData.Suffix21221
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.BetaIrreducible2Modes
public import Draft.Core.GateRowsData.BetaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.BetaIrreducible2Rows5

def input0 : Chunk := ⟨15,
      wordBlock 18 60 0x55bc557495606d59035644d595b571915d645765166ca5a4096c645b591b02e6c1d9b9026ea25bb61740cdd90376a25dba478075e1ad7a409e91a7a649ea647ad31eb5c7ae92b02eac3dab481ad326bcd2af44abda2af6aad11bb5326dd94b8076e48d4e4695dac59bc96cad6c079b8d26eb25bb59740ade0357a34ab01ead526d02bb76b2e035 ++
      wordBlock 18 60 0xb84cd36564dd45377176e31e918af6b6e40dbb4aae1734dac56ca5744addae1558d957715654d695b6c1b9baa178275e982ad306bd2ab41dad0f6b44cedc54b940136ce4db596d125b6556da576c6ddb4c76d8de912bb69538804f2b556b1571b168806c3b9ba996eb85d0f6782d5e8c2ac17ab541b45ced4e9b71b136364d9d937494f6893daa ++
      wordBlock 18 10 0xad616bc25b94213d9555b39eb63af655b19d741bad0ee⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : BetaIrreducible2Modes.m2034.check models[3]! input0=true := by
  apply ModeRow.check_shared (columns := Suffix21122.fits)
  all_goals decide +kernel

def input1 : Chunk := ⟨17,
      wordBlock 18 60 0x14910527414d9053a41520454c91552459031644c595b18910636418e9064851923468d21a408691a1a64a32468c99a3a898eb263cd28f68a5244949d25a1b96b2662449ad326b5c9b34ab076ad206b4a9af44ad11bb5206dd94b8076e485b9236ec64bb4483236152a4581b189d0642d8ed665dac989d2b01ead526d02bb52a6dd64b76b2e035 ++
      wordBlock 18 60 0xd2a23dad949c25a0b971526b9c9b0966ca59b38ab4a8af6b6e17396c2ee0b50d30459431a30a32c68f0b652f69a86e6a89ad306b4e9b43dad440192b65b4c96d8e5c649b6566da5bb2b6ed95bb696edad0c898342d0e6685236153a4581318dd0640d1a06e3a999ac6eb05ead506d12bb45cee15b0c91832660d20434a90d32438d20e4083992 ++
      wordBlock 18 8 0x1a50e3d9596e326b63af6566b0bb43bae133⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : BetaIrreducible2Modes.m2034.check models[3]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix21122.fits)
  all_goals decide +kernel

def input2 : Chunk := ⟨21,
      wordBlock 18 60 0xd9e29b02e6e409b992740cdd9037644dda6476a25dba478075e9027a469ea647ae92b02ead206b4a9ad326bd12b40ced481b5326e01db9216e48dbb192ecd2cc0bb3246cc99b3689cdc4b3749d40cf5244d49d35689d5bc7601dd891363646c079b0f66e349bac96ed65d02b780d5e8d2ac07ab549b52a6d549b7592ddacb80d7502bd4e936792 ++
      wordBlock 18 58 0x7ad8ebd95d5b39d06eb43bae133cc27761737604dd90276e32e40db9206ece2cc89b3244cdd45d12bb82d7305e6ea85e09d7a60ab06ead306dc54d44cf5344d5d47609dd9c29db4c76d71e912ad226eda5bb6b736cecdb5b36f6d4991b0ee6ea65bae1743d9e0b57a30ab05ead506d173b71b2dd54b856f31add44af5384d86776732⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : BetaIrreducible2Modes.m2034.check models[3]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix21122.fits)
  all_goals decide +kernel

def input3 : Chunk := ⟨22,
      wordBlock 18 60 0xc99834a90d324354914910527414d9055491640c59131656c624418d9064851923468d21a408691a8c91a32668cbda3a898eb263cd2949125a1b96b265d94989126b4c9ad726c2d9b2b66cd2cc0bb3246cc99b3689cdc4b5033d49135274d5bc75749d9b283236152a4581b189d0642d8ed665dac9b44b3792d4e936035d89d363a4d9bcb6792 ++
      wordBlock 18 57 0x23c15d585a3d959ad8f56ced85ce5a0b971526b9c9b0966ca5d5bdb319d96c2f305e0d50435ad1650c68c21a60a32c68eb8652f6cc2b75344d8277615bd8c03670a0c9d864ad96d325c64975926da49b6973676cdb3b36d6d499032260d0b4399a148d854e91604c640d1a06e3a998f4aa6b1bd44af5384d86776732d9e283246⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : BetaIrreducible2Modes.m2034.check models[3]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix21122.fits)
  all_goals decide +kernel

def input4 : Chunk := ⟨24,
      wordBlock 18 60 0x39cc8ea5c4f2b556b1571b16880cc6b7512bd4e13619dd8dd363842d204b7122de48bb6135204d6d135bc4db1b39214e48d39b28e71239e48eb4c4d8d937494e40956d155d2559035644d5d6459b2969025b0b56c645b593302ecc91b3266cdd275364d5a275749d8d90b6762ed64da6439bc9391a576b166f2cc07b3792d40af53a4d80d766f2 ++
      wordBlock 18 58 0x5583b52c6d5858b5853ad8d56ce5b38b56ce4f297309dd85ccbaa135dc4da0b36c2d361655bd9670a5b09730eecdd4756f6351a3319d2d958d4e94e6696ca5cc178e40d39614ea1b3ac6ceb8c4f0b556365a06d695bd4d135374d8277615bd8d10b6d62dbd8ba8936d30db644db2936ce4db596d955b69736cacdb5b36f62d100d676⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : BetaIrreducible2Modes.m2034.check models[3]! input4=true := by
  apply ModeRow.check_shared (columns := Suffix21122.fits)
  all_goals decide +kernel

def input5 : Chunk := ⟨0,
      wordBlock 18 60 0x88cc22ce290cc24b0b934a8942d256b496d625e489a1b26c6ca63629bc4aa1b2ad64ab612ae90c42d316b4c63631b28c6f24606d195b470b51dac498d9267649bc5281b4a56d2c644b695463651b294749530b54daa8686e1b5c870b61cd2888da22f6908da42f692a264b4b930b64cad252a49b592a99126f24a469468986d661d12909d24dac ++
      wordBlock 18 60 0x48d91478a8755222e6902b6448d9132494e926a6527324a66a4374931b0991026e70c52831c28c78a3282d1616461611c5448981277188ac22aa18ab862c25912224a0b933a8ab63312b4ca8932b25191a4646d1992473491d1251bda1dad889da2a648ae922c648b590946826970a7322a468c46832e3117514626126b14a2614274531b214a9 ++
      wordBlock 18 15 0x98d248e924549241b8a8584827542b0904cc911b2644caae1316351953481d92266⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : BetaIrreducible2Modes.m3816.check models[3]! input5=true := by
  apply ModeRow.check_shared (columns := Suffix21221.fits)
  all_goals decide +kernel

def input6 : Chunk := ⟨1,
      wordBlock 18 60 0xb00d6c036b12b6c5adb30b51751462611b5949ac52ca5509d194a96a669aae172e3296d1a7552a6f2ab389181b46441195b476512636499d9281b4b1912d64518d94676536a990ad66d71a0766a991c0ad72a25cb4ba446e9d12a81daac64ab696c076b03dac488b36a91cad49bc9291a532b54dac66349a0f6703d9cac9a456ea15bb1526cdac ++
      wordBlock 18 60 0x46c6d2b1b650b5a133710b6909da5e4ac58d4aa66a771656b5ab9c712b5c5ad7282ea133a8bdac06e46a6594e9a5d452732458591b5c4b0954b4b652a1985066971a09d6a261aa996aa86906ea51a296d6a9bc6c6cab33aacd2a4646d1d12476b546f66606d9913664699a1b66c6da033680d9a81b6ac6dab636ad91c035700da95ada70b69dad ++
      wordBlock 18 4 0xb1dc5c468b0cc2c70a⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : BetaIrreducible2Modes.m3816.check models[3]! input6=true := by
  apply ModeRow.check_shared (columns := Suffix21221.fits)
  all_goals decide +kernel

def input7 : Chunk := ⟨3,
      wordBlock 18 60 0xb05cecc6c056b418d20644019920898023a40a460295b109c042f6112221a1b870b61d94876b2223688bda2b618b6964236909c242f692a264ac9936aa901ea446e94a8a734a9d12a7652a076a83daac64ab696c076b03dacdaa050b414a90606c22360a06c4236109d0442d86c6e1b598744a2b1b909d24b4ca456e94a9a856ead64ab68ac549 ++
      wordBlock 18 60 0xad904468840b610ad86e721d5488b9a4035902b6991aa73aaa133b0bda975192e301b5c0ad844b4b8807622a08b096906ea7152c133b11a2ccea0646822761123444a9876aa1dad889d222768ae922c648b59295ada72b6a036b1236c4a9b12b6c5adb30b6ccad053a416d106d6426f20a6684b4c88cc24330934aa96d1a7552a6f2aa46aace2 ++
      wordBlock 18 13 0x1a5ca654c1b9c0ab842a64846b62b9c906b6909db16344a0b904cc1850⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : BetaIrreducible2Modes.m3816.check models[3]! input7=true := by
  apply ModeRow.check_shared (columns := Suffix21221.fits)
  all_goals decide +kernel

def input8 : Chunk := ⟨7,
      wordBlock 18 60 0xb1236c5adb30b6ccadc40af102dc88db2266c8bdb2676d00bb4035d08d994a966a65cdaca5b469d54a9bcac274c6d67291ad2d3190ad646b5991066649a0766a991aba4702b5ca89a446e9cd2a744aa076ab192c076b03dac4c9c446f16d6c5c4b211bc856f2364d02b74689d1d2598d2683d9a91a703da915ba52a6a15bb152711adc8e9341ad ++
      wordBlock 18 60 0x6654dad64a5e4ac58dc8b9b4ac9733aaa771c6e71909d656b5ac64701b9ca0ba5c4aa133ab096c06eb0bdb109dc585b191bc656f295bd2a25ace2a5d474b8c6614198986a261ada5a51a296d6b11a2c508c8a832330d04cf4330d12a34b4b640b5981b6656d9b1b680cda0366a06da95b6ad8dc035700da901da40ae942da56b6a033a80dac42d ++
      wordBlock 18 3 0x19ceab1dc72b9c⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h8 : BetaIrreducible2Modes.m3816.check models[3]! input8=true := by
  apply ModeRow.check_shared (columns := Suffix21221.fits)
  all_goals decide +kernel

theorem span2034 : BetaIrreducible2Modes.m2034.Ranked models[3]! BetaPrefixes.p33 7 12 :=
  (((ModeRow.Ranked.leaf (j:=7) (ids:=BetaPrefixes.p33) input0 (by decide +kernel) h0).append (ModeRow.Ranked.leaf (j:=8) (ids:=BetaPrefixes.p33) input1 (by decide +kernel) h1)).append ((ModeRow.Ranked.leaf (j:=9) (ids:=BetaPrefixes.p33) input2 (by decide +kernel) h2).append ((ModeRow.Ranked.leaf (j:=10) (ids:=BetaPrefixes.p33) input3 (by decide +kernel) h3).append (ModeRow.Ranked.leaf (j:=11) (ids:=BetaPrefixes.p33) input4 (by decide +kernel) h4))))

theorem span3816 : BetaIrreducible2Modes.m3816.Ranked models[3]! BetaPrefixes.p33 0 4 :=
  (((ModeRow.Ranked.leaf (j:=0) (ids:=BetaPrefixes.p33) input5 (by decide +kernel) h5).append (ModeRow.Ranked.leaf (j:=1) (ids:=BetaPrefixes.p33) input6 (by decide +kernel) h6)).append ((ModeRow.Ranked.leaf (j:=2) (ids:=BetaPrefixes.p33) input7 (by decide +kernel) h7).append (ModeRow.Ranked.leaf (j:=3) (ids:=BetaPrefixes.p33) input8 (by decide +kernel) h8)))


end Seven.GateBits.BetaIrreducible2Rows5
