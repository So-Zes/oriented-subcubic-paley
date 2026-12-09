module

public import Draft.Core.GateRowsData.Suffix311111
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.BetaIrreducible25Modes
public import Draft.Core.GateRowsData.BetaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.BetaIrreducible25Rows20

def input0 : Chunk := ⟨98,
      wordBlock 18 60 0xc8c17231dc9a07268dc9d9b291dd044f4303d1c0b4913d252f495bd2d6d91ab646b599926664d9a64681d9a1a56a991aa896b695c076721cdc9927264dc9ab729cdca89a447696d6a744aa073a846ea4c9a9336a4f1a9476ac64ab476c4c9b133710adc456f12aec4d9b16aec5c4b215ec8d934689d2d2d90ae701cea11db01cf10aec457b211d ++
      wordBlock 18 60 0xa519a951ba740accd1c6c6b274cc9d93295ed0ab74313d1a0591aa652b9988666911a27469215a48d69695a5ad6a215adad702a5c489712a5c5ad7290dcb93a419a9266a4b5a92f6a51129446a5bda9c44a81d2a264a89d2a2f6ab336ad05b03c6c113b09cec2f6b13d6c503b1416c91ab340b1166c5a1b1766c644b191ac656f195ec8237215c ++
      wordBlock 18 3 0x19ba26a235aa44⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : BetaIrreducible25Modes.m2542.check models[3]! input0=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input1 : Chunk := ⟨99,
      wordBlock 18 60 0x681d9a8706a98daba0701d5c1ad709c1c488716a1c843721c1c87372221c990726a1ca7372a2290f6a54629d10a744aa065a81cea11ea8bc2a460a91d6a4c8a93c2a918b0bc2c4f0b1bcacd12c42b31116c456f115cc4aa312acc4d731366c52a31712c6d73215bc857b2300c8d932918d052f415bd0aa34688d2d2d9990a447aac65b01cf1716 ++
      wordBlock 18 52 0xa518d9a626a2369466c444b276464e819a6668235a48d69695a8856aa329266a4c5a9912a71829c62a89d2a2f6ab18ead18b1116c912b344316a8c656f208dc85732285c92b72688c9a372766ca56f2b18cad734306d0c43468dd24034910d244b491ad252f4b5b646b595a866e519ba467651a073⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : BetaIrreducible25Modes.m2542.check models[3]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input2 : Chunk := ⟨101,
      wordBlock 18 60 0xd2d2990ad66101999266e91a2606a1c1aa606ae91c076709c1c84072109c870721c9c9aa72a25cdaaa54629918a7356a0f6a8982a460a9326a4cda93c2a500aa462ac60b03d6c2f0b1326c4cdb1402c6f2b332b10adc457312aec4d9316aec5c4b20adc847b2159c8c632918cad6740add1d2590ae6ae86911ea7352a0f5b132310aec447b1716 ++
      wordBlock 18 56 0x70645a1a46a235c9a9b33472764d1a0591aa649819266652b99a6069235a8856b2b5ada4711c1c48971235c5a9729c29066a499a9316a5182951ea7182a266a8bd2a2f6ab336ad18b03c6c6f1b2322c910b34431912c8237215cc8a172306c8c7b24adc9a07268dca5672b18cad73408dd0c0b4310d12b74710d24034910⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : BetaIrreducible25Modes.m2542.check models[3]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input3 : Chunk := ⟨105,
      wordBlock 18 60 0x66e91a8706aa25aba06ae91c075701d9c08b709c1c5a872109c87272221c88b722adc990726a290f6a446e9500a54629d10a744aa065a83daa11ea8982a445a9182a475a9322a519aa462ac64b046ec2f0b13c2c6f2c42af1116c4a1312a8c4ab31310c4c7b1360c52a3211ec8c032358c9d872958cad6740add1d21a07572a2eac65c5c5b40ab ++
      wordBlock 18 45 0x19a626a2369466b34471112c9a334149d0c4d9266669999ba068235a48d69681aa8c729c29066a499a9316a644a9c62a89d2ad18b1116c913b3442cd13c5aa3195bc8237248dc92b7268dca5674113d0aaf4711d24434912d252f495b646b191ad656a19880⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : BetaIrreducible25Modes.m2542.check models[3]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input4 : Chunk := ⟨106,
      wordBlock 18 60 0x652a19880662a19ba4676b1aa896ae91c08b71221c4a872201c883722a1c992726a9ca89736aa911ba54029518a5b5a9cd2a7442a0f1a83daa119a9336a4f1a93d6a500a9406a518a9466a6f1aa462c0f5b1326c4cdb140310abc456f1286c4abb1358c4d831364c5abb1910c82b7215bc8d632364ca5632b59d052f42a8642b9ca8ba83d710ae ++
      wordBlock 18 56 0xc4589a1a46a235c991b0c42cd11c6d832764d0c4d91aa672a19daa69215a48d6b691c489712b69310a5b4a96f6a644ea2f4a8c62accdab462ad19b03c6c2f6b0c02c910b3442cd13c456b208dc85732161c8a172560c9a372760cad732b60d044f42abd0c0f4310d12b746a8d1c434711d24434913d252f495bd2d6d90ab⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : BetaIrreducible25Modes.m2542.check models[3]! input4=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input5 : Chunk := ⟨108,
      wordBlock 18 60 0x652a198a866649999366991a073681d9a1a56a201aa646aa25ada5706a9c1ad71221c4a8721cdc88072221c88b722a1c9927264dc9aa729cdca8872a25cdaaa41da911da64429c64a74429d12a81daa119a846ea500a9476a918ab192ad1dc4c031310c4d9b14a8c5c4b1b5cc8d932366c9d872b61d0aa34712d1d21c073706aec073c457b211d ++
      wordBlock 18 52 0xc85319ba2a519acd11d052591aa669999ca8676a9a48069221a888a499a9446a59daa264a89d2a318b09cec276b0c02c473b1416c910b3442cd15c459b16a8c5c571766c644b1913c85732548c95832760c9d9b291dcad632b60d044f4310d1aa74711d240f4910d244f4948d256f4b5b646ad91ad⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : BetaIrreducible25Modes.m2542.check models[3]! input5=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input6 : Chunk := ⟨112,
      wordBlock 18 60 0x657819920664c1b5c08bd422f608e9424c90933424f50969425ad0b69442f611324454b116ac45ad1252c495b126484993126a849ab12d2e121c848b2128685b5a1a1b870aa1cad87356223488bda2a1b8a8722ac98b0764033908ca4233928ce4ac9c42b7111dc4a1b12aec4d931366c5abb1712c856f2364c9a27414bd1a2710aec457b211d ++
      wordBlock 18 60 0x6d9828cd12bc44d93840aa162a89b3646cdc9d9343130764828f50ad702b640b59043ab1153a16ae8686a1ad68921626c98b0722ccd90bd6462a91b2646f191bda4a3292b3a4af1932a71166c52bb1766c646b208dc85732363c92372505c94772681c9a372766ca4774113d0c0b4489d12a744add152f46a9d1c0b490304bd8136605b58195b ++
      wordBlock 18 3 0x1ba20559817aa⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : BetaIrreducible25Modes.m2542.check models[3]! input6=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input7 : Chunk := ⟨113,
      wordBlock 18 60 0x968025a50a56c2da51152c45ad11bc848c812348494b1256c4990126a04b4b840ba122e848d2128484aa216d68686e1a1e872b61cd288bda2a1b8a8724033908ce428090aa246f2928ce4ac892b2a4c2b932a310acc456f1300c4c431366c82b7215bc857b2318d052f4488d1a234b4b056a0199008bc042f01132045a8872b242f0c457b1716 ++
      wordBlock 18 47 0x4d4b86b4b111206e902b5c0ae92162e8923626f68aa322ac88b0722c858b23646c8933224cd0c459b16acc8237215cc8a172363c92372500c9a23268dc9d9b2900d12b7468dd1aa3491a04bd8139404e8015ac056b418d206358195b065781d9408bd823a408e9424c8⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : BetaIrreducible25Modes.m2542.check models[3]! input7=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input8 : Chunk := ⟨114,
      wordBlock 18 60 0x8e9023a50933425590958425ad09bc4295b0ad642b610b69442f61133445491252c495b126404b4b8407a121e84a02128484aba12d684bda16d68687a1ca8872b6201d88a0222f68ab262c1d90aa24ac9932af115bc4aa312aec4c431358c4d8314a8c5abb20adc9d8740add052f4548056a019580664029581152045a8872b22a1992a2f10ae ++
      wordBlock 18 45 0x1ad606e8240f1c6d802ba40b69042f510e4216ae85bda1ad68aa3246f192bc64c889322e4cd5c54031686c5ab3208dc92372558c9583268dc9d832b58d044f4303d12af44add1a374710d1c47491304bd8139404e8013a40556016d60656c1d9408bd82358⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h8 : BetaIrreducible25Modes.m2542.check models[3]! input8=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

theorem span2542 : BetaIrreducible25Modes.m2542.Ranked models[3]! BetaPrefixes.p331 34 43 :=
  ((((ModeRow.Ranked.leaf (j:=34) (ids:=BetaPrefixes.p331) input0 (by decide +kernel) h0).append (ModeRow.Ranked.leaf (j:=35) (ids:=BetaPrefixes.p331) input1 (by decide +kernel) h1)).append ((ModeRow.Ranked.leaf (j:=36) (ids:=BetaPrefixes.p331) input2 (by decide +kernel) h2).append (ModeRow.Ranked.leaf (j:=37) (ids:=BetaPrefixes.p331) input3 (by decide +kernel) h3))).append (((ModeRow.Ranked.leaf (j:=38) (ids:=BetaPrefixes.p331) input4 (by decide +kernel) h4).append (ModeRow.Ranked.leaf (j:=39) (ids:=BetaPrefixes.p331) input5 (by decide +kernel) h5)).append ((ModeRow.Ranked.leaf (j:=40) (ids:=BetaPrefixes.p331) input6 (by decide +kernel) h6).append ((ModeRow.Ranked.leaf (j:=41) (ids:=BetaPrefixes.p331) input7 (by decide +kernel) h7).append (ModeRow.Ranked.leaf (j:=42) (ids:=BetaPrefixes.p331) input8 (by decide +kernel) h8)))))


end Seven.GateBits.BetaIrreducible25Rows20
