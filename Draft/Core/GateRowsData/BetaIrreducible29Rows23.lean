module

public import Draft.Core.GateRowsData.Suffix32111
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.BetaIrreducible29Modes
public import Draft.Core.GateRowsData.BetaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.BetaIrreducible29Rows23

def input0 : Chunk := ⟨210,
      wordBlock 18 58 0x4d9196d4c5b5716d646c199b0767464dda4376e8de1ad7a649eb4cac0bab429ad2a6b4c9b444ed11bb8336e48dbb192ecd5bb416ed125590d5713560d1e81c7ac75eba5ad0aab5aaaf2babcd64e119674c6c2a5b8816e219ba666ee8ab446b41d2d0f1b510edcd1b744ee11a4f0a956315a069d9934f0b93d66558cd68447aa36b502⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : BetaIrreducible29Modes.m1006.check models[3]! input0=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input1 : Chunk := ⟨211,
      wordBlock 18 54 0x7686de1a57a6b2e01c4dd99595b57651664259b29691a5b1956d5c6c0b9b06676911da63769cddb9478235e1ad7a871eb4cac0bab066ac3dadd94b9236ed025590dea65559d1674c6e989ba66ad11ab506b41d2d443b5112e11a4f189b842741cd3c2e4f59956335a071684476651e8847aa36b502af19ae4ca⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : BetaIrreducible29Modes.m1006.check models[3]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input2 : Chunk := ⟨212,
      wordBlock 18 60 0x55b4557115640d5913576516c1d5b1116c645b195bb617644dda4476a25db9476e91e08d786b5ea44ac0bab0f6ad0a6b4a9ad326d113b446ed4c9b8076e0cdb9236ec44bb116ec6555c4d574b561d1e88c7a875ea457a996bcd64f585681d5a115b0a96e205b8867a216d0f1b5112d503b7346dd13558c5b0aeb5406e445b93353c2e76651ea8d ++
      wordBlock 18 14 0x59991b161b4651e195599116645740c6b42ead33ad474b740d362e4d8d93761⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : BetaIrreducible29Modes.m1006.check models[3]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input3 : Chunk := ⟨213,
      wordBlock 18 60 0x4d9c9374955b4557915990966ca5b0756d5a5b591b0766e6a9da8976e45dba478235e0ad7ad31eb5c7ae92b02eac19ab076ad2a6b4c9b5206e01db8336e48dbb336ed0256351694c7a876b5aaaf419674c6c6a5b8866e989ba666ee89d88176645e885b846938424f589563159d2968426c2b9bba1b7352e4cd4f0b9695c76652b442af19ae4ca ++
      wordBlock 18 2 0xac1c93636⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : BetaIrreducible29Modes.m1006.check models[3]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input4 : Chunk := ⟨214,
      wordBlock 18 60 0xb86b6e5adad3c9ba467a65536464dd25382a55c4557495656d66425b0b56c626c199ba896ed85d0337464dda8376e4de1adac19ab4a9b40ced113b446ee01db9476ec62bb4553c4655c4dea1d7ae96b462ad6aabd164f585681d6c2a5b1aa6e119b8816e989ba6676206b446b7446dd13b846938424f0a9681a7664eb501b5406e11d558cee4ca ++
      wordBlock 18 1 0x1db5b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : BetaIrreducible29Modes.m1006.check models[3]! input4=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input5 : Chunk := ⟨215,
      wordBlock 18 60 0x78572d1194d919571155e455d9459b296d646c1d9b9aa7690dda8376e45dba47a649ea1c7a991eb4cac0bab066ad2a6b4c9ad6a6d113b446ed4f1bb112ecd25590d57137a072b5aa6c6a5b1aa6e119b8816e999bba2741d2b446b43c6d443b5112dcd1b7446dd13b9112e4cc4f589584359d29695a6ee85d843b54053c2e558cd681c5a112bc66 ++
      wordBlock 18 2 0x7a6b1b1a2⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : BetaIrreducible29Modes.m1006.check models[3]! input5=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input6 : Chunk := ⟨216,
      wordBlock 18 60 0xb51d136324e0a9390255b4557495765166ca5b0b56d5c5b591b9027464dd91376911da7476e4de0ad786b5e9927ae92b4c9ad6a6bd02b444ed11bb5326dc64b8076e48dbb112ec65bb32aed0555c4d58d47ac75eba5ad6aae51a4f585674c6c6a6d074b43c6d444b540edd13b84693c2a59d29681a6ee85d993b911556335a111d9947a111ea8d ++
      wordBlock 18 2 0x6e646b1a9⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : BetaIrreducible29Modes.m1006.check models[3]! input6=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input7 : Chunk := ⟨217,
      wordBlock 18 60 0xad3c96644b51d136664d9c936764dd2557115640d591357651664259b29691a5b1916c656c199b0766ea25da8b76e51e08d786b5e91a7a912b066af34ad113b446edd94b9236ec65bb409571355d2d58747ae96bcd64f585b0a96e205ba626e999d074ad11ad074b7446dd13b84693c625a109d8837aa32b501b5406e4455a111d9947a212e4ca ++
      wordBlock 18 4 0x76d2eb116b86b5e9ac⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : BetaIrreducible29Modes.m1006.check models[3]! input7=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input8 : Chunk := ⟨218,
      wordBlock 18 60 0x4d8d956d155c4557915644d5d6459b296c2d5b5696d5c5b591d91376a25db9176e91e01d782b5e9927ad71eba4ac0bab0f6ad0a6b4a9af68ad11bb5326e01db8336e48dbb32aeccc55c4d574b56351694c7a875ea85ad6aabcae59d31681d6c2a5b1a96e205b88676206d0f1b540edcd1b744d3d62558c5674a6ee86b5014f0b9d9947aa36e4ca ++
      wordBlock 18 9 0x1d08b6c689b991740c5d191ad0bad111b7406dd03⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h8 : BetaIrreducible29Modes.m1006.check models[3]! input8=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input9 : Chunk := ⟨219,
      wordBlock 18 58 0x6e919e905ac6a536464dd2556d155d255d6457651664259b296c2d5b591b0767464dd91376e45db9376e91e1ad7ad71eba4ac1dab4c9ad6a6d11bb53c6ec62bb416ed1555e4d58d47a875eba5ad6aabd06af45ae51a4e119681d6c6a5b1aa6e999bba2ad41ad503b744d3c2a59d29681a6ee85e842af18ae11db9415563376652bc66⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h9 : BetaIrreducible29Modes.m1006.check models[3]! input9=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input10 : Chunk := ⟨220,
      wordBlock 18 57 0x136464dd25382a4e40957495b5316d5c5b591b0766ea25bb617464dda4376a2de1ad7a649eb4cac0bab066ad2a6bd12b444ed11bb8076ec64bb416ed125590d5713560d1ea1d7ac75eba5ad0aab5aa59d31b0a96c6a9b8466e205bba2ad11ad074b510edd11b744ee11a5a069d993ad406d073b94153c2e4f59956335a112bc66⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h10 : BetaIrreducible29Modes.m1006.check models[3]! input10=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input11 : Chunk := ⟨221,
      wordBlock 18 59 0x1364655b45581b560cd5d9459b296c655b5716d64782b5e1ad7a649eb5c7ae92b02eac19ab4c9b53c6e48dbb116ec64bb349564356351ea457aa15eba5ad6a9563459d3168456c6a5b8466e999bba2741d1d991ad11ad0f1b43d2d443b5112dcd1b91113d6259d29695a6ee85d0737610dea8cb91153c2e4f59956335a111d84476652bc66⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h11 : BetaIrreducible29Modes.m1006.check models[3]! input11=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input12 : Chunk := ⟨222,
      wordBlock 18 60 0x4e4093da25640d5c645765169025b1156c645b195b9aa6ea25d193769d1db9376e51dba3782b5e1ad7a649ea447ae92b02ead0a6b4c9af40abda2b444ed11bb5206d4c9b7192e01db8336e48dbb416ed12bb47557137a875eba5af2babcd6b946956745a07568456c2a5b8816e21ad074b43c6d503b7346dd13b84693c2e558cd684476652b502 ++
      wordBlock 18 7 0x137a255e5166456c68ad4744d8b93636⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h12 : BetaIrreducible29Modes.m1006.check models[3]! input12=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input13 : Chunk := ⟨223,
      wordBlock 18 60 0x5a4696c1d5b1116c625b531b0667690dda7476a25ea647ad31eb5cac0bab0f6ad0a6b4a9ad326d4f1b8076e48dbb409564355d2d58347a071ea1daf2babd06af45ae51a4f0a5674c6c2a5b8816e219ba626e999d07476205e885ad41ad443b5112dcd1b846938424f1895631741cdd843af18ae4cd4f0b95633559cd681c7aa36b442af19ae4ca ++
      wordBlock 18 6 0x76d6deb1a4d8a537665656d6642⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h13 : BetaIrreducible29Modes.m1006.check models[3]! input13=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input14 : Chunk := ⟨238,
      wordBlock 18 57 0x23b661610c64851a40869928f68a5ad19887262449ad726c1c9b356b02eac19ab0aeac3dab4a9ad326bd12b53c6e01db8336ec64bb416ed1d0d68852d11611068448f59abcd60ce8858d1973466285ad11ad443b5112d503b7346dd13b846833661664c64cd8ca1a52349a872d0730d6a852f18ca063cae948c66a1d9aa36bc66⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h14 : BetaIrreducible29Modes.m1006.check models[3]! input14=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input15 : Chunk := ⟨239,
      wordBlock 18 60 0x18c0a3a668ed9a5243b8072e0ca0cbd833060e348390214e5053a41610c595b18e9065ad1a108691a8c8da32669686e5a3496a3262449b2366cad9b34ab02eac19ab0f6af34add94b9236ec640d10858841910868841a5326a85af41abd1619532523398a16b506b41d2d443b5112e11a0cd9a52349a872bc62b41cc59941932a3c2eaf19ae442 ++
      wordBlock 18 6 0x96d2e5b63b82b6e1ad149cc5363⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h15 : BetaIrreducible29Modes.m1006.check models[3]! input15=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input16 : Chunk := ⟨240,
      wordBlock 18 60 0x1a336b4aead33ad0d1b446432f60d58453941552458831640c59131656c63a41921632f68ed865a19968c65a8b96b465d94989126cad9b356b02eac2bab0f6ad326d4f1b7192e01db8336e48dbb112ec65bb33433011611058841a11068848f35a52d1af35ad074b5112d503b744c64cd8ca1a52849aa32e445b93343361166523cae948c65281 ++
      wordBlock 18 2 0xe358554b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h16 : BetaIrreducible29Modes.m1006.check models[3]! input16=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input17 : Chunk := ⟨241,
      wordBlock 18 54 0xe40855491a40a3ac98f58a5a19968c65a8196b525af4976526b5c9b356b02eac19ab0aeac3dab429af68ad481b53c6e01db8336ec62bb336ecd20d10853911910868cc1a53233a1af2babd060ce8ae11a0d6a452f419334695a8ca1a52f49ab32bc62b7350336116650654a8ca063cae94a066a1d9aa36b442⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h17 : BetaIrreducible29Modes.m1006.check models[3]! input17=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input18 : Chunk := ⟨242,
      wordBlock 18 60 0xe358539318e9469958e99a3ace9720e5d93ac0aae01a0c91833060e10839020e6a854811552458831640c65ad1a10868ca1a40a32668ea263b619686e5a3396a0e5a899b0766c2d9b32a6cd2ac19ad033b446ee51dbb41435a21910a3cd6ad0aabcd60ce8a5233ad11add11b744c5993af18ae11db941433611932a328194a066a1dad10abc66 ++
      wordBlock 18 8 0xb422ed1a396d8ed489b86b6e41d0d3ca6ba5⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h18 : BetaIrreducible29Modes.m1006.check models[3]! input18=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input19 : Chunk := ⟨243,
      wordBlock 18 57 0x2b1aa0e64855491610c63a41a64a3ba18f6aa5a8b96b465af49887262449ad726cca9b34ab02eac19abda2b53c6ec640cc0435a214c0453911611058f41a11068cc8f59a52d10ce8858d1195323ca9948ce528397346b446b43d2d443b5112d503b7446dd13b9112e4cc0d6a66accb41cc33610ce8458d41952a3281af19ae4ca⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h19 : BetaIrreducible29Modes.m1006.check models[3]! input19=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input20 : Chunk := ⟨244,
      wordBlock 18 60 0xaf6a6d0d1b833055491a40869928eb263b618ee863d628f68a5a1b968ce5ad196b525af4989126cad9b32a6cd2ad326d113b5326d4f1b7192ec65bb32aecccbb47433a90d58835a21611058f41a11068848ce8652d19aa16b42a195325233973466acab41d2d444b540edcd1b744ee4cc0d6a4599394a125cd4b8476e4450cd84654a94bc6e4ca ++
      wordBlock 18 4 0xad3cab0f2ac6a6b1aa⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h20 : BetaIrreducible29Modes.m1006.check models[3]! input20=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input21 : Chunk := ⟨245,
      wordBlock 18 60 0x8e99ab062ac2a6b0f2b51d2e0cab923032f60cc1838420e34853941552459031656c63a41923465ad1a408691a8c91a32668ea263b61949d25a8396a2e5a8c976526c859b2b26cad9b32a6cd2ad2a6d113b7652ec62bb196ed020cc0434421611064428caa63cd69aa16bcd6ad11ad074b5112e11a98a12b5010cd8459941932a328194a06e4ca ++
      wordBlock 18 4 0x98e92b0d69ae9463a5⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h21 : BetaIrreducible29Modes.m1006.check models[3]! input21=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input22 : Chunk := ⟨246,
      wordBlock 18 59 0x554bad21ad0d11640c63a41a64a32f68eb263d628f68a5a19968c65a8396a265ad196b525d949ad726c859b34ab02eac2bab0f6ad326bda2b53c6e01db8336eccabb336ecd50cc0435a214c045391163d068cc1a53233a18f35abcae0ce8858d1b43d2d503b744c35a919334695a8ca1a6accb9334336116650654a8f0ba52819a8766a8d⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h22 : BetaIrreducible29Modes.m1006.check models[3]! input22=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input23 : Chunk := ⟨247,
      wordBlock 18 59 0x2b1aab4346e0cc0c91833061a10a3ac98ed863ba18f58a5a1b96b325ad196b525af49ad726c2d9b32ab066ac1dad113b53c6e01dbb18aeccabb332ed050d10835a214e4458f41a330694c8ce863cd694b46b42aaf45833a216344654c948ce5cd19ab2ab446ad41ad0f4b540edcd1b744ee11ab933035a91664e6accb735033611952a6a1d⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h23 : BetaIrreducible29Modes.m1006.check models[3]! input23=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input24 : Chunk := ⟨248,
      wordBlock 18 60 0xac0aab1aaaf446d111b51cc35490e40839aa149d054811620c5903196b469021a64a3a89968d25a8196a265a8b988726b4c9ad726c1d9b0b6b066af44ad11bb7192e01dbb192ed05bb44aed15bb47458441a1123d660ce88654c8f2a65233ad11ad074b510edd13b846833661664e6a1cad406e11d0cd8435aa1a572328194a066a1dad40abc66 ++
      wordBlock 18 11 0x25b639b68ae1ad9ae9463a28ce8a3a668ed9a3ba29490e5d93⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h24 : BetaIrreducible29Modes.m1006.check models[3]! input24=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input25 : Chunk := ⟨249,
      wordBlock 18 55 0x2b1a9ac6a839aa15524584318e9069928ed863ba18f58a3da29686e5ad196b5262449ad726c859b32a6cd2ac0bab066af68ad4c9bb196eccabb33035a214e4468441a33233a18f59a52d19aa1433a2163465233973466285ad11ad0f4b510ee4cc0d6a452f4948d2d073b735033610ce8452f116650654aaf19ae4ca⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h25 : BetaIrreducible29Modes.m1006.check models[3]! input25=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input26 : Chunk := ⟨250,
      wordBlock 18 60 0x1921469021a64a32f68f68a52749686e5a3396a325ad196bc65d949b356b02eac2bab0f6ad0a6b4a9ad326bd12b444ed4c9b7192e01db8336e48dbb196eccdbb356ed05bb46835a214b4458441621068448c8a63c868f35a6a85af2b833a2948ce6a1ab41d2d503b744ee11a1664c64cd8ca1a52849aa32e4cd0d6a852f11665232819aa36b502 ++
      wordBlock 18 6 0xb50cc58810d32454c9153c463a4⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h26 : BetaIrreducible29Modes.m1006.check models[3]! input26=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input27 : Chunk := ⟨251,
      wordBlock 18 60 0xb81923b66ad2b832f60cc1838d20e4085364153c458431a34a5a3496a065ad1988726b5c9b2b66cd2ac0bab066ac2bab0f6ad0a6b4a9ad326e0cdb9236ec64bb336ed02bb44834421611068441a53252d19aa16b462af41abd161634662859ab2ab506b510ed444b7346e11a0cd9a32869a872bc6214bc464ca1a57232818f0ba523194a06bc66⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h27 : BetaIrreducible29Modes.m1006.check models[3]! input27=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input28 : Chunk := ⟨294,
      wordBlock 18 53 0x1ba89b446ed4c9b7192ed05d446f5274d5bc760add8d936702d9c49e95c7ac75eba5ad6aabcaeaf35ae51accaa75231d59cf574b6c2a5b1aa6e119b8866e999bba2741d1d8817a216b446b41d2d0f1b510edcd1b744ee11acc2a73302d4c0f615cd8c17668dd9d31d993b9337336676111e844ad40b5281⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h28 : BetaIrreducible29Modes.m1006.check models[3]! input28=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input29 : Chunk := ⟨295,
      wordBlock 18 56 0x76d6eed95cdb5b36f27a6b352336c0b9d873769cde08db7652ec65bb40aed1acc0bb3166cc99b3766d456f5234d4d9360add8d7366cad9c09e95c7a915ea657ae96bc2eaf35abd06d5d2dba626e999e885ad11ab506b510ed444b846b615cd8a176302d9a31b842741cebc62b41cf3366d8a11d88476651ea8dad40ae4ca⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h29 : BetaIrreducible29Modes.m1006.check models[3]! input29=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

theorem span1006 : BetaIrreducible29Modes.m1006.Ranked models[3]! BetaPrefixes.p331 74 104 :=
  (((((ModeRow.Ranked.leaf (j:=74) (ids:=BetaPrefixes.p331) input0 (by decide +kernel) h0).append ((ModeRow.Ranked.leaf (j:=75) (ids:=BetaPrefixes.p331) input1 (by decide +kernel) h1).append (ModeRow.Ranked.leaf (j:=76) (ids:=BetaPrefixes.p331) input2 (by decide +kernel) h2))).append (((ModeRow.Ranked.leaf (j:=77) (ids:=BetaPrefixes.p331) input3 (by decide +kernel) h3).append (ModeRow.Ranked.leaf (j:=78) (ids:=BetaPrefixes.p331) input4 (by decide +kernel) h4)).append ((ModeRow.Ranked.leaf (j:=79) (ids:=BetaPrefixes.p331) input5 (by decide +kernel) h5).append (ModeRow.Ranked.leaf (j:=80) (ids:=BetaPrefixes.p331) input6 (by decide +kernel) h6)))).append ((((ModeRow.Ranked.leaf (j:=81) (ids:=BetaPrefixes.p331) input7 (by decide +kernel) h7).append (ModeRow.Ranked.leaf (j:=82) (ids:=BetaPrefixes.p331) input8 (by decide +kernel) h8)).append ((ModeRow.Ranked.leaf (j:=83) (ids:=BetaPrefixes.p331) input9 (by decide +kernel) h9).append (ModeRow.Ranked.leaf (j:=84) (ids:=BetaPrefixes.p331) input10 (by decide +kernel) h10))).append (((ModeRow.Ranked.leaf (j:=85) (ids:=BetaPrefixes.p331) input11 (by decide +kernel) h11).append (ModeRow.Ranked.leaf (j:=86) (ids:=BetaPrefixes.p331) input12 (by decide +kernel) h12)).append ((ModeRow.Ranked.leaf (j:=87) (ids:=BetaPrefixes.p331) input13 (by decide +kernel) h13).append (ModeRow.Ranked.leaf (j:=88) (ids:=BetaPrefixes.p331) input14 (by decide +kernel) h14))))).append ((((ModeRow.Ranked.leaf (j:=89) (ids:=BetaPrefixes.p331) input15 (by decide +kernel) h15).append ((ModeRow.Ranked.leaf (j:=90) (ids:=BetaPrefixes.p331) input16 (by decide +kernel) h16).append (ModeRow.Ranked.leaf (j:=91) (ids:=BetaPrefixes.p331) input17 (by decide +kernel) h17))).append (((ModeRow.Ranked.leaf (j:=92) (ids:=BetaPrefixes.p331) input18 (by decide +kernel) h18).append (ModeRow.Ranked.leaf (j:=93) (ids:=BetaPrefixes.p331) input19 (by decide +kernel) h19)).append ((ModeRow.Ranked.leaf (j:=94) (ids:=BetaPrefixes.p331) input20 (by decide +kernel) h20).append (ModeRow.Ranked.leaf (j:=95) (ids:=BetaPrefixes.p331) input21 (by decide +kernel) h21)))).append ((((ModeRow.Ranked.leaf (j:=96) (ids:=BetaPrefixes.p331) input22 (by decide +kernel) h22).append (ModeRow.Ranked.leaf (j:=97) (ids:=BetaPrefixes.p331) input23 (by decide +kernel) h23)).append ((ModeRow.Ranked.leaf (j:=98) (ids:=BetaPrefixes.p331) input24 (by decide +kernel) h24).append (ModeRow.Ranked.leaf (j:=99) (ids:=BetaPrefixes.p331) input25 (by decide +kernel) h25))).append (((ModeRow.Ranked.leaf (j:=100) (ids:=BetaPrefixes.p331) input26 (by decide +kernel) h26).append (ModeRow.Ranked.leaf (j:=101) (ids:=BetaPrefixes.p331) input27 (by decide +kernel) h27)).append ((ModeRow.Ranked.leaf (j:=102) (ids:=BetaPrefixes.p331) input28 (by decide +kernel) h28).append (ModeRow.Ranked.leaf (j:=103) (ids:=BetaPrefixes.p331) input29 (by decide +kernel) h29))))))


end Seven.GateBits.BetaIrreducible29Rows23
