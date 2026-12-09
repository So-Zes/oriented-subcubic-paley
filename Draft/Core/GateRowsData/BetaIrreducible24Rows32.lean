module

public import Draft.Core.GateRowsData.Suffix31121
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.BetaIrreducible24Modes
public import Draft.Core.GateRowsData.BetaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.BetaIrreducible24Rows32

def input0 : Chunk := ⟨48,
      wordBlock 18 60 0xb140ecd13056b4195a08e904549116a61c2a8734a22f4930ae4cada446e9cd2a76b2a0f1a846ec033b01d6c1abb12a2c4c90a64429930a65443a386a222d9590e824ba39358a4da2a5220136404e8025ad12348495a1264e128084a1212f488a022ac98b2b64280a7192a440a9416c11bb110015a8066421cac87352a075ab194299010e82ad15 ++
      wordBlock 18 10 0x640a1da2a446a1aca92d86ad130a20048808490213a0⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : BetaIrreducible24Modes.m1300.check models[3]! input0=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input1 : Chunk := ⟨49,
      wordBlock 18 60 0x92e8019000a20212468b2a6424090a0e9506a718ac50108e90295b1152445ad8734a23a090bda4caba72b29cd2a83daada5b02aec0f60a654436386a2e1ace90e824b63a533acc6504bd813a009520254912342128084a1212f088a022cad9334aa440a9116a4c8a9402c440b344815a80656023a010bc045a8872b24a8ba81d428d010d8294c8⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : BetaIrreducible24Modes.m1300.check models[3]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input2 : Chunk := ⟨50,
      wordBlock 18 60 0xa200490390a0ea42da9216a48d06460199208e9045a988bd24ac9930b64ca8932ae901ea40ba90aea446e94a8a734a9d10a76b2a11bb02aec0f5b03dac4cd0a440436310e8a1a8886a2e1a8e92d8e4d629368a94ceab346ad11093342548096a6128084a1a228090a02a4cdb140019580a5604548873522a19a83d4154810d821acc8b356acd5 ++
      wordBlock 18 6 0xa768ac0f1b10a61aca8b6501900⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : BetaIrreducible24Modes.m1300.check models[3]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input3 : Chunk := ⟨51,
      wordBlock 18 60 0x664822701152445a9116ac45ad870aa1c2d8734a226088bd22b6192b264c2ba446e911da744aa01da80d6a0f6a846ec1abb1324154c0a64429930a65443a386b3a2cd18b352426092e8e4d62a5332acd4b318013640952425ad12340495a1264e12f68ab269440a9102a500a9416c44008bc042f08735242f0a447aa11d053221acca5322ad15 ++
      wordBlock 18 10 0x86b2a2d940610019000a1004840a511acd1306460195a⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : BetaIrreducible24Modes.m1300.check models[3]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input4 : Chunk := ⟨52,
      wordBlock 18 60 0xb140415ad06460199208d904549116b61a1e86d721c2a8a86e2a1c8ad864a89932a2901ea744a9d15a80d6a073a81daac64ab696c02bb01dac0abb12a2cdaa0553829100a64c299510d9843a210e8e1a8886a2e2d959298e4b639368a9488b318c25480952425ad12560499284a02228090a029c64a940019580a5621c2ca8476c073055204360 ++
      wordBlock 18 10 0x8ad321a1a932a6911aa81d019000a2004910a511aa42d⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : BetaIrreducible24Modes.m1300.check models[3]! input4=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input5 : Chunk := ⟨53,
      wordBlock 18 60 0x92e8428401210e124684e829446a718015ad8687a1cd2888d222f4908ce4b4b930ae4cada407a9cd2a76b2a073ab182ada5b1326cdaa05538299510d8e1a888b3462cd48b65643a09358aacd1ab352ad95b318ecda204bd0136604e8025a912568495b848da128084a1222808b2b642809286e9440a9102a445b11001990116a2a075b01cc43a0 ++
      wordBlock 18 5 0x2cda9a768a9daaab6924b61⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : BetaIrreducible24Modes.m1300.check models[3]! input5=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input6 : Chunk := ⟨54,
      wordBlock 18 60 0xb1206911aa76aac4a90a200488084e822a8cb344c23a41132445ad870aa1c2d90bda901ea40ba90aea72b2c02bb01d6c1abb12a2c4c9b36a814ce0a64c43a210e8e1a888b34643a092e8e9488ab34413a00933425a8096b4499384a02128688a022a898b2b64280a51029c64a9102a505b046ec440b34481990a81d6a11d0a64043a086a322cd5⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : BetaIrreducible24Modes.m1300.check models[3]! input6=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input7 : Chunk := ⟨55,
      wordBlock 18 60 0xa718aa48db344018d606460227008d921b5c8734a223488bda2a1c908ce4a8992b2a4b4b930ae4cada40ba9d12a8076a076a847aac64b00aec4cd0553842608b34642609298e4b63a533aacd1b318c12f604d9848d01256e123484a1a12f08aa262cada51029c64a9102a500b344818d010bc044c886872911ea83d414c80a3422cd5a5322acd5 ++
      wordBlock 18 6 0xb12a419000a1004840124021246⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : BetaIrreducible24Modes.m1300.check models[3]! input7=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input8 : Chunk := ⟨98,
      wordBlock 18 60 0xc85732234c89d322f5d02a74631662199ba3ab2b6c503b34571234c8c15915e646b599926664da0356a865aa63a407a911ba44769c2ca8076a11bab192c0f6b06aec4c9c42b720f5c857b2366c98c7402bd02bb4632d1a27468e66a39a9936a655cba2a533acc63d0d8dc843a94171286701cdc1aba83d6a11dc4579ca6372e8eacd5c5a3b174e ++
      wordBlock 18 16 0x6640ac481c891191aa66069995e681d1ab5c702a6911aa70aaa074b03c6c429b16af111a⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h8 : BetaIrreducible24Modes.m1300.check models[3]! input8=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input9 : Chunk := ⟨99,
      wordBlock 18 59 0x346d0a446b16ca7286dcb5bc58da9c2ca76b2a0f6a847aada5b00aec5a8c89c322f0c8d932366d00af42f0d1a2346f26a441a9957298a9488a533aad10ab656cc60c5a232716d09834363641d9988066e91a88072101c84372201c990a9102a445a9322c500c4a031300c4c1b20adc8a03415b681d6911ec45799a8c6a641ca63a5323174e⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h9 : BetaIrreducible24Modes.m1300.check models[3]! input9=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input10 : Chunk := ⟨101,
      wordBlock 18 60 0xd1c41a01d680d5aa196ae929daca8076a11eb03d6c0f6b1326c4cdb36ab115cc807720f5c847b2270c8bc32364c98c726f1d02b742f0d19cb4689d1a399b4c6a441a99172981cba1a533aacd4b3183174ac5d332710641d998406a101c84072109c992a5102c440c4a1b1300c4c1b1364c8c034300d1c4990aea447aa0f5b1323111ea5322acd5 ++
      wordBlock 18 14 0xb120746d1a446ac0f1b10a6c5a9c8bd340a9d18c5c95aa9206cd10c49831636⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h10 : BetaIrreducible24Modes.m1300.check models[3]! input10=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input11 : Chunk := ⟨105,
      wordBlock 18 59 0x199586ad669dacab696c0f6b16a316d6c856f2270c8bc346f2d1d259a8b6a441a99572981cb63a522294ceab656cc65c5a2316cec9c5b4260d0d8d9076662019ba4686b5a8406a201aa8972101c8427220dc990a43da9500a9102a445a9322a501b046ec440b344b1280c4a131300c4c1b1360c8a03415b681d5c0aba4479a990a53234360⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h11 : BetaIrreducible24Modes.m1300.check models[3]! input11=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input12 : Chunk := ⟨106,
      wordBlock 18 60 0x6656b22f4c8bd740a9c58db16f666561a01d680d5a9586a865ab596ae92901ea52a2c4a8b1327101ec40bb201dc83d72364d02b59a8b66a399b4c6a441a99172d8dcba172e8a9488ab352ad10c5a23174cd0d8d98806a201c8807220dc992a43da9500a9326a501b14031280c4a1b1300c4d832280d046f4300702aea0f5d02af474aab3574360⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h12 : BetaIrreducible24Modes.m1300.check models[3]! input12=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input13 : Chunk := ⟨108,
      wordBlock 18 60 0xc88d740a972d85aa887286eac2dab6b71636d1c45902e64579a0356a561ab59a407a902ea52a29d12a80d6c4a8b30aacdaac40bb2035c856f2364c8d999a8866a2da9106a655cba2ab442ad11c5d319076662019a646a201c84372201c8837264a9500a9402a505b046ec500c4a031300c4d832280c8c032689d0c01c1abb01cf40abc5d3b4360 ++
      wordBlock 18 5 0x3274c681d2911aa81d2cdad⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h13 : BetaIrreducible24Modes.m1300.check models[3]! input13=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input14 : Chunk := ⟨112,
      wordBlock 18 60 0xc857340a9d18c746f19368c2505124084903c8c1743030664844c91133445ab870aa223488bd62a1b8a8722da592a264b4bc42b7111dc80d720f5c857b402bd00cf4073d02b740aed18cb474e05334154e0a64c299510d9a1ace8b3462d959298e4b6392e8f174c04bd813640933425ad848d212868aa271286c4d921a1cc457b211dc5a3b174e ++
      wordBlock 18 13 0x3102ac99d0144606408290510c0c191a089d21a1a8b1924c29932a7111a⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h14 : BetaIrreducible24Modes.m1300.check models[3]! input14=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input15 : Chunk := ⟨113,
      wordBlock 18 57 0x22da40a10028801210c490084e822ac8c8a1045ad8687a2234888da2a1b8a8722da592b224aca930ae4cadc81d7215ec8d932366d00af4033d19c8154e0a65443638b65643a09298e4b639318b174cc9c5b426004bd813a004e9025a884a02228090a031300c4c1b43000664022f0116a21a1c88bc3115e0532028d010e83174e⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h15 : BetaIrreducible24Modes.m1300.check models[3]! input15=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input16 : Chunk := ⟨114,
      wordBlock 18 60 0x92e80290012100490388a122a8cd0c0f471108e9044cd116b62236909c24a88930b7101ec40bb115bc80772035c81d720f5d09c347490533828d10a654436386a221a8b86b3a4b63c9b47271004e8013a4093342548096a025ad848da128084a1a2cadc4a131286c4c031360c8c0342800656019900a56045a8872b22a190a64043a0c5a3b4360⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h16 : BetaIrreducible24Modes.m1300.check models[3]! input16=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input17 : Chunk := ⟨115,
      wordBlock 18 60 0x124022285c9a34195a08e90291810bd845a98734a1d94876b2223688bd24a89932b64daac40bb10adc80d720f5c85672270c98c740add19c814cd0533828d51098043a286a3a1ac88b34642609318a4da2c5d2b174cc9c432716d098013a409324254912340495a84a1a12f48b2b71300c8c0343000634044c8c447b474a0532028d08b357168e ++
      wordBlock 18 11 0x34029d02a74631d1bc62d9492d864ba1c5a3428400a4004840⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h17 : BetaIrreducible24Modes.m1300.check models[3]! input17=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input18 : Chunk := ⟨116,
      wordBlock 18 56 0x8a98025050a10028800a40048401240e2ac80664819938b697115bc5b5b2035c847b215bd19cb46f2d1d2414ce0a64c299510e8843a386a2e1ac88b6564b6392e8f1688c9c57271604bd8254812340495b1264e128084bc22c2dc4c1b1360c8c03411bd0a00195808bc24a8b930ab111ed02ac14c80552028d010d834360⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h18 : BetaIrreducible24Modes.m1300.check models[3]! input18=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input19 : Chunk := ⟨117,
      wordBlock 18 60 0xa40048431240c49131246f1246d0578191808bd042f2116a61a1e8734a2234888da2a1b8a872423692b2a4daac40bb10abc456f215ec8d932366c9bc74689d1d38154e0a344291010e8a2cd49298e4b63c5d2b271004bd01366093242548096a4495884a022280c4a031360c4d9b2300d046f4300065621a1c870b24a8b055204360c9c474360 ++
      wordBlock 18 5 0x22c648b693215c86b282880⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h19 : BetaIrreducible24Modes.m1300.check models[3]! input19=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input20 : Chunk := ⟨118,
      wordBlock 18 60 0x1240c195a0664823a4112a21c2a8734a22f4908ce4c2bc5c4b2035c81d7211bc89c326f1d00af4033d18cb4688d1d2428d10a65443a286a222cd18b3522d9590e824ba3c5a23174ac5d332715d098012f404e8013a40932425a91264e128084a1212f488a022ac98b2b642809286f1284c4d932280056a01990116a21cac87350299010e821acc ++
      wordBlock 18 9 0x3102a0640b111a86b2828400a2004840122004902⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h20 : BetaIrreducible24Modes.m1300.check models[3]! input20=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input21 : Chunk := ⟨119,
      wordBlock 18 60 0x8b6524ba00a100290012100490388a122ac8d0c0f471106348295b116b61d948b1962da590bdb115bc5b5b2075c8567215bd19c814ce0a654436386a2e1ac88b6564b639318b2716d0d8c12f604e8013a40952448d084a02128484bc24280c4c031306c4d832300d0c0015a806560199008bc023a01152045a888bc24a8bc447b40ab0a3432711 ++
      wordBlock 18 1 0x22da4⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h21 : BetaIrreducible24Modes.m1300.check models[3]! input21=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input22 : Chunk := ⟨120,
      wordBlock 18 60 0xd18c7463686b2a4ba10a4004903c9a374303d1c4423a4116a61cd2876b222f4c407b102ec42b72035c98c740add02bb47490553028d50a440299110e8a1a8e86b3a2cd49368b174cc9b472710d0d8c12f6093342548096a4495a84a02128684bd222808b0b71280c4d832300d046f428006560295892a2f40abd1d28154810d822cd5c5a3b2711 ++
      wordBlock 18 1 0x22da4⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h22 : BetaIrreducible24Modes.m1300.check models[3]! input22=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input23 : Chunk := ⟨121,
      wordBlock 18 60 0x540028400a40048401240c19180656823a4116a61c2a8734a1d94876b222f4930af111dc5b5b2035c847b26f1d00af4033d19cb46f2d1d2414ce0a64c29951098043a386b222cd18b3522d95909824ba39318a4da2c5b3b174ac9c432715c9c5b426004bd024c9096a449938b0b64a1bc4c031306c4d932300d0c0022f011323111e0532028d0 ++
      wordBlock 18 3 0x22da48b6524b61⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h23 : BetaIrreducible24Modes.m1300.check models[3]! input23=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input24 : Chunk := ⟨122,
      wordBlock 18 60 0xc446b22740a20029001240f2748d1c4419188687a1c2a888d222368a873102ec42af1712c80d7211bc8d932366d18cb4689d1d24154e0a44029930a65443a28b6564a6392d8e4ba3c5a23174cc9c432715d0d8f4366095202549096b449581256c4993848d2128088a024280c4c032280d046f4280115221c2c92a2e4c2ac4578154810d83174e ++
      wordBlock 18 2 0xc99d22c64⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h24 : BetaIrreducible24Modes.m1300.check models[3]! input24=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input25 : Chunk := ⟨123,
      wordBlock 18 60 0x92e8428400a2004843c491b22848687a1cd2888d22da5930af2075c857b2270c8d932366c9bc7402bd02b74688d1d24154e0a344299586a222cd18b3522d9590e824a6392d8e4da2c5d2b4260d0d8c12f404e8024c90952425a9096b4495a1264a123684a02128488a0242809286f1280c4a131366056a01990116a21a1c872b0299010e83174e ++
      wordBlock 18 3 0x22da4d19da1aca⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h25 : BetaIrreducible24Modes.m1300.check models[3]! input25=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input26 : Chunk := ⟨124,
      wordBlock 18 60 0x88a122a8c08e9044a8870aa1c2d92b264c2bc407b102ec447716d6c5c4b2035c81d72631c9bc7402bd00cf40add02bb46320522043a210e8e1a8886a3a1ace8b3462d9590e824ba39368b2715d098013a004e9024cd096a025ad1264e123684a02128688a022a898b0b64280c4a031284c4a1b2280d0a0015a8066421cac0a64043a08b357168e ++
      wordBlock 18 6 0xa10028801210048801240e13a0⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h26 : BetaIrreducible24Modes.m1300.check models[3]! input26=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input27 : Chunk := ⟨125,
      wordBlock 18 60 0x1210c4900849831260c9a3418d21152e1cd2888d222368a8724a8992b2a4c2b932b7201dc80d720f5c89c32364c98c7402bd02b74672d1a3828d510980436310d9a1b4c909824a6392d8f2716d0d8c12f004bd8136612340495b848d212868b0b71300c4c1b20adc8c0343000634022f0113221a1c870b22a19c42bb111e0532028d08b357174e ++
      wordBlock 18 3 0x340a90a1002900⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h27 : BetaIrreducible24Modes.m1300.check models[3]! input27=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input28 : Chunk := ⟨140,
      wordBlock 18 60 0xc499b12f6c8c17430325e489a1e298d4aa1c310a4c5ad318c4cb4b45b59181a465791c2a4b1912da5518c54daac42b7111bc456f115cc5c4b2035c83d7211bc856f2364c8d9b402bd00cf4073d02bb4689d1a389b4c29e54cb6332e8926d14b3552d955318d4da2d0d98ca1b32c6d2c2d5210f128626870a6312a867115ec8474cba345d3b168e ++
      wordBlock 18 18 0x2521b2244d1b449b1a32b251daa499d3111ac85732234c89d340a9d1bc49aced098ca48d4610d4993⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h28 : BetaIrreducible24Modes.m1300.check models[3]! input28=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input29 : Chunk := ⟨141,
      wordBlock 18 59 0x3424329220a48d293211c6249d3948d0526431260d1c40aa1cc81d7215ec8bc32364c8d9b402bd01cf40add1bc8948826a309b4c29e54cb6332e8128d04a4412d955318f168cd0983436325400a500296a0a5ad31400c7123286d16764a10148405210d495bc4a031306c8a032300d0c00971626870c5a84b197111ec4579174e5318b174e⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h29 : BetaIrreducible24Modes.m1300.check models[3]! input29=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

theorem span1300 : BetaIrreducible24Modes.m1300.Ranked models[3]! BetaPrefixes.p331 26 56 :=
  (((((ModeRow.Ranked.leaf (j:=26) (ids:=BetaPrefixes.p331) input0 (by decide +kernel) h0).append ((ModeRow.Ranked.leaf (j:=27) (ids:=BetaPrefixes.p331) input1 (by decide +kernel) h1).append (ModeRow.Ranked.leaf (j:=28) (ids:=BetaPrefixes.p331) input2 (by decide +kernel) h2))).append (((ModeRow.Ranked.leaf (j:=29) (ids:=BetaPrefixes.p331) input3 (by decide +kernel) h3).append (ModeRow.Ranked.leaf (j:=30) (ids:=BetaPrefixes.p331) input4 (by decide +kernel) h4)).append ((ModeRow.Ranked.leaf (j:=31) (ids:=BetaPrefixes.p331) input5 (by decide +kernel) h5).append (ModeRow.Ranked.leaf (j:=32) (ids:=BetaPrefixes.p331) input6 (by decide +kernel) h6)))).append ((((ModeRow.Ranked.leaf (j:=33) (ids:=BetaPrefixes.p331) input7 (by decide +kernel) h7).append (ModeRow.Ranked.leaf (j:=34) (ids:=BetaPrefixes.p331) input8 (by decide +kernel) h8)).append ((ModeRow.Ranked.leaf (j:=35) (ids:=BetaPrefixes.p331) input9 (by decide +kernel) h9).append (ModeRow.Ranked.leaf (j:=36) (ids:=BetaPrefixes.p331) input10 (by decide +kernel) h10))).append (((ModeRow.Ranked.leaf (j:=37) (ids:=BetaPrefixes.p331) input11 (by decide +kernel) h11).append (ModeRow.Ranked.leaf (j:=38) (ids:=BetaPrefixes.p331) input12 (by decide +kernel) h12)).append ((ModeRow.Ranked.leaf (j:=39) (ids:=BetaPrefixes.p331) input13 (by decide +kernel) h13).append (ModeRow.Ranked.leaf (j:=40) (ids:=BetaPrefixes.p331) input14 (by decide +kernel) h14))))).append ((((ModeRow.Ranked.leaf (j:=41) (ids:=BetaPrefixes.p331) input15 (by decide +kernel) h15).append ((ModeRow.Ranked.leaf (j:=42) (ids:=BetaPrefixes.p331) input16 (by decide +kernel) h16).append (ModeRow.Ranked.leaf (j:=43) (ids:=BetaPrefixes.p331) input17 (by decide +kernel) h17))).append (((ModeRow.Ranked.leaf (j:=44) (ids:=BetaPrefixes.p331) input18 (by decide +kernel) h18).append (ModeRow.Ranked.leaf (j:=45) (ids:=BetaPrefixes.p331) input19 (by decide +kernel) h19)).append ((ModeRow.Ranked.leaf (j:=46) (ids:=BetaPrefixes.p331) input20 (by decide +kernel) h20).append (ModeRow.Ranked.leaf (j:=47) (ids:=BetaPrefixes.p331) input21 (by decide +kernel) h21)))).append ((((ModeRow.Ranked.leaf (j:=48) (ids:=BetaPrefixes.p331) input22 (by decide +kernel) h22).append (ModeRow.Ranked.leaf (j:=49) (ids:=BetaPrefixes.p331) input23 (by decide +kernel) h23)).append ((ModeRow.Ranked.leaf (j:=50) (ids:=BetaPrefixes.p331) input24 (by decide +kernel) h24).append (ModeRow.Ranked.leaf (j:=51) (ids:=BetaPrefixes.p331) input25 (by decide +kernel) h25))).append (((ModeRow.Ranked.leaf (j:=52) (ids:=BetaPrefixes.p331) input26 (by decide +kernel) h26).append (ModeRow.Ranked.leaf (j:=53) (ids:=BetaPrefixes.p331) input27 (by decide +kernel) h27)).append ((ModeRow.Ranked.leaf (j:=54) (ids:=BetaPrefixes.p331) input28 (by decide +kernel) h28).append (ModeRow.Ranked.leaf (j:=55) (ids:=BetaPrefixes.p331) input29 (by decide +kernel) h29))))))


end Seven.GateBits.BetaIrreducible24Rows32
