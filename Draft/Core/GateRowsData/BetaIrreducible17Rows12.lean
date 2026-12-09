module

public import Draft.Core.GateRowsData.Suffix32111
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.BetaIrreducible17Modes
public import Draft.Core.GateRowsData.BetaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.BetaIrreducible17Rows12

def input0 : Chunk := ⟨223,
      wordBlock 18 60 0x74901d246ac3d6d11e4e40956d15656d6a1c5b0b56c625b191b2866d205d481782b5e48d7ad32b0aead2a6bd12b5206d6d1b92353a634ed8d5cd559b39b02b75215e01e78579e24678a1ab02bac1cee246b8c1958405a10168436e991d07676101d8427a101e843ad102b500b43dad500b744ae440b93253c626e109384359d39ba63b7356e11e ++
      wordBlock 18 5 0x1db4b76d31501db9a395716⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : BetaIrreducible17Modes.m3322.check models[3]! input0=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input1 : Chunk := ⟨238,
      wordBlock 18 60 0xe4083da21491059031a4086b4c8cbda34818d2a63ac98f68a54819686e5a1c96b2662449ad326c2d9b356b076ad206b902af68ad481b5b46d6f1b610ee902bb19038430e40c39930ed8c548515334550518d9866ce8e98e3b638ee8e50f597656624699a3ab02bac1cee01eb891a5286af19033661664c64cdb94165cd598a1ad505b7356dd15 ++
      wordBlock 18 8 0x8dbda5b5b96d72ec2dbb6b6e02e1a40ee843⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : BetaIrreducible17Modes.m3322.check models[3]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input2 : Chunk := ⟨239,
      wordBlock 18 60 0x1640869908d21656d69ad6ebda5b5c5ad8d0ba102e8430e1083902196b469021a46a33668f18a62449b34ab842b610ee842bb1903b6315114636619b3a302b8e98e3b6397656601e99b3ab02bae10edd95b891ae6ce0ce8033a40d6b452f61634058d21664232808ca123cad94a0252f094bda6280ad102bc65b43dad440b910262849aa32e445 ++
      wordBlock 18 8 0x9457ad01e1ae9263660e4003ba415b585900⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : BetaIrreducible17Modes.m3322.check models[3]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input3 : Chunk := ⟨240,
      wordBlock 18 60 0xe40069001a40c69908d2163da5ae102d840ba102e903ba46055011644c595b1891063a48cbda5a1996b266244ac0bab0f6b5bc6e244bb19039030ed8c54451521454cd19b3a30ab8ed8e5d959807a66ceae40ee01e0ce9035a81664064c91952632808ca12528094a1a6a899aa2eb440ad116bc64af196e440193366284b54065cd598a1adcd5 ++
      wordBlock 18 2 0xb80b83880⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : BetaIrreducible17Modes.m3322.check models[3]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input4 : Chunk := ⟨241,
      wordBlock 18 60 0xee9230adad216b840b6342d910b718ae840ba40038420e40839920ee8453a415e4468421a6486acc1ad306b5c8d2063b618ee863c628f58a5481958c65a1997652b02ead2a6b842af68ad6d1b8076e48dbb18854851891866ce943d6e01eb891ae6ce0cd9052f01634058d21932064c994bc2b440b41dad440b932232869ab325cd598a1adcd5 ++
      wordBlock 18 4 0x8c3d65b5996d72e02e⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : BetaIrreducible17Modes.m3322.check models[3]! input4=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input5 : Chunk := ⟨242,
      wordBlock 18 60 0x1491856d61a2006903949025246ae102bc2db6342e01bba102e9030e10839020e6483da21640c65051a40869928f18a5a899b0b6b266b40ced903bb1883ba3154145d951891866ce8ed8e3ba3976566246ac0aeb0abb40d6e246b9b3835ad14bc058d016348654819526328094a0252f094bda62809aa266a8bad102d440b744ae4c8af18add15 ++
      wordBlock 18 3 0x2e02b96d66d01d⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : BetaIrreducible17Modes.m3322.check models[3]! input5=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input6 : Chunk := ⟨243,
      wordBlock 18 60 0x1a40069031a4625246b6442e900ba40c399214910548115324550115e4459031656c69928c99a3d628f68a56d196a265d94ac0bab076af68ad4c9b5c46d843b7192e6cabb192ecd20e10c39031891863668c2ae3a638ed8eb02bac1cee2460cd8033641932465488ca0252809734a62809aa266a8bad402dcd2b9326e50094bd25cd49ab32dcd4 ++
      wordBlock 18 9 0x2d01e16d66579196d66ec2cb80b839001644066c9⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : BetaIrreducible17Modes.m3322.check models[3]! input6=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input7 : Chunk := ⟨244,
      wordBlock 18 60 0x8c9823b649ad66b840b6102e840ba40c390215b44579119d2869021ab306b4c8ed863d6295b465ac999b2abcd2b644edc64b8912e6caba46aec64bb19439930ee8c5445154163ba3940d65485ac0aeb9030ce9035a80d6b459901664a32808ca123cad94a025cd298a026a1bad102b445af196d440b734ae44014bd2528498a126a8cb7352d505 ++
      wordBlock 18 6 0xb80ac36f296d66d01d1a40e30ad⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : BetaIrreducible17Modes.m3322.check models[3]! input7=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input8 : Chunk := ⟨245,
      wordBlock 18 60 0x95b5ab840af696d11eb6342e840ba40038420e40855011644c62441a40a3b618f18a6cd2ae10adc64b9b2ae842bb18aec640e40c3b6315114624619b3a30ab8ed8e5d959891add95b891ae6ce0ce8033a40d6a035ad14bc058d01664064c81952232808ca12528094bc252f698a026a899aa2eb440ad116bc64af196d076b5102dcd2b9102e4c8 ++
      wordBlock 18 5 0x25b5915b5869038d2165246⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h8 : BetaIrreducible17Modes.m3322.check models[3]! input8=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input9 : Chunk := ⟨246,
      wordBlock 18 60 0x1a402b0f5ad216d910ba402e9030e6483da214e90550115e4459031a6486acc1ad3232f68ee863d628f68a56d1968665a8997652b02eac2bab0f6ad326bcd2b5b46d6f1b644ee01d0e40c3b631521454cd19b3a30ab8ed8e503599a3a66ceb807833600cd9064c919522328094a0252869aa2eb500b9326e50014bd26accb73526286b43d6dcd5 ++
      wordBlock 18 7 0x2b6f1bb0b6e02eb8a183900164405958⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h9 : BetaIrreducible17Modes.m3322.check models[3]! input9=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input10 : Chunk := ⟨247,
      wordBlock 18 60 0x9ad66b840af0b6d8d0ba102e900ba40c38420e40857911a6486acc1ad3232f68eb263b618f58a3da2940ce5a1b96b26601d9ad726c2a9b352bda2b40ced903bb18aecd40e64c3ba3154145d951891866ce8ee8e5035976566246ac0aeb903b8c1833a41634058d21932252f094bdab440ad416d076b5102dd12b9102e4c80d6a66accaf18add15 ++
      wordBlock 18 8 0xb80ae5b5996d72d01d1510232f08eb325246⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h10 : BetaIrreducible17Modes.m3322.check models[3]! input10=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input11 : Chunk := ⟨248,
      wordBlock 18 60 0xaf6b6e900ba40c39020e6483da21491055491640c65051a408691a8c99a3a898f68a5a1b968725a8996a2e62449ad326c2cac1dad711b610ed903b8076ec640e20c39030e64c3b63154145d9518918674e8e98e3b63940d65d959807ab02bac1ceb1abb40d6e01eb891865488ca02528098a026a8bad402b505af192e5001664ed501b5416dd15 ++
      wordBlock 18 10 0x96d66ec2d98d9ad01db80b838801491858801a40e5246⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h11 : BetaIrreducible17Modes.m3322.check models[3]! input11=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input12 : Chunk := ⟨249,
      wordBlock 18 60 0x196a252469ad6ee840ba10c3ba115324579118e9066ca1a6486acc8c99a3ba18f58a3da296b2666caac0bab076af68ad8430e10c544515214674e8ed8e5d959807ab843b7656e01eb891833a00ce9035a80d6b458d21664064c98ca02328494a025cd298a026ac9ad102b445af192bc65b5102e4c994a125cd498a126a8c9ab32dcd4b9116d445 ++
      wordBlock 18 5 0x2d01e16e845ba496d663033⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h12 : BetaIrreducible17Modes.m3322.check models[3]! input12=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input13 : Chunk := ⟨250,
      wordBlock 18 60 0xd21438801a40e30adae102d840ba102e9030e40856d11640c624418e9065ad1a40a30ae8cbda56f19686e5a8c9b0b66cd5ac3dab4a9ae40abc2ab5206dc64b8912ec640e64c3ba315214550518a1a3ba3943d6668e99b3ab02bac6ac33a40d6a059901664864c98ca02528094a1a6ac9ad102b445af196e44098a125cd598a1ad445b7356dd15 ++
      wordBlock 18 2 0x8c3d6e02e⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h13 : BetaIrreducible17Modes.m3322.check models[3]! input13=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input14 : Chunk := ⟨251,
      wordBlock 18 60 0xba10ee9000e10838d20e40852441a4686b4c8d2063cd29520656d1968665a1b968725ac9989126b4cac0bab0aeae40abd12b610edc64bb1903b631521454cd19b3a3a638ed8e5035943d6624699a3ab02bac1cee246b9b38336414bc058d01634864c819324695b94a1ab440b41dad0f6b5102dd12b9102e4c88ca1a52349a872bc6298a1adcd5 ++
      wordBlock 18 9 0x25b5b96d7039001640869188d216b900b447ae840⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h14 : BetaIrreducible17Modes.m3322.check models[3]! input14=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input15 : Chunk := ⟨294,
      wordBlock 18 60 0xac1dab0f6ac99ab4c9ae40abda2b5b46d913ba40b3481cda27511bd456f5364d5b475913d89136505da46b6b4c75215dd9578079e0ae78579e246ac1ceb1abae40ee246b9b3b3903ced8f5035d43d7511dd5215ba64741d9e843ad416e11bcc2b75286741cdd993b8476e4cdb941730aeccd99b8436e98dbba3b5416dcd5b74576286d9a3b674e ++
      wordBlock 18 15 0x1db5b76d71edaaadbc6edaabb6b736f1cdbdb5b5c6ca19bda2786b5e48d7a649eb4c⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h15 : BetaIrreducible17Modes.m3322.check models[3]! input15=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input16 : Chunk := ⟨295,
      wordBlock 18 58 0xadbcab5adaf696d4c8b5c4ad716cd217515ed4d9b56f277652b0f6b9b2ae902cdc4b66cada40b6b5c75115dd957857add95b807ae246b8c1ae6ceced8db1ad6ee91d9907a101e8437a202b440ad402d500b932330adcca033284ccc033364d4a035300d5c5b615bd8a01b8427aa32bc62d8a11b8436e98dd075b5116e11ed857b6306⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h16 : BetaIrreducible17Modes.m3322.check models[3]! input16=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input17 : Chunk := ⟨297,
      wordBlock 18 60 0xac3d6b4cdae102e9006f6a9d48177651e48d7a56ab5a9af68ad6d1cdd273902ced875364d5b47601ddad31e01e782bad485b807ae246b8c1ae6ced40d750f56c2b5b8406ee91d07676101d8427a101ea89ad102b500b43dad440b5402dd12b940330adccc035300d5c4b5716d8c01b842af18ae4cdcc2bb3286b43d6dcd5b847b611ed8a1b668e ++
      wordBlock 18 7 0x330f57b691edacd6d675b5c6d215bdac⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h17 : BetaIrreducible17Modes.m3322.check models[3]! input17=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input18 : Chunk := ⟨301,
      wordBlock 18 60 0x7b6b2b6f2d6d65e9587a56eb5adb532352f6d8d81bc6277651e1adac3dad711b9b2aec64cdc4b515bdaa31bb6375115dd95b7656e306b9b3b3883ced8f66ce6e101bba476109d9907a101e8807a20eb445ad402bc64b5402e11bb9322e500b940730adcca033284ccd835280d4c035306d856f6280d9a2733066c2adb883741d6d075b51176306⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h18 : BetaIrreducible17Modes.m3322.check models[3]! input18=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input19 : Chunk := ⟨302,
      wordBlock 18 60 0x7a56eb0f5ad336e918cd21735006f689bdaa76a25dd9479235eb4cac3dab4c9af68ad2f4b5c46d913b9237302ecdd27374ad640f6b4c6ed8dd485b9b3b3b63d40d750f56e201d88076649e8807a20dea89ad402d500b846ee4c9b9402e501ccd833364d4a035286d4c03615bd8a036300d9a25b0aeb5407674a6c2adb883b43d6dcd5cc2af6286 ++
      wordBlock 18 8 0x7656ddda47b6a9edacb80bb501d6f691e958⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h19 : BetaIrreducible17Modes.m3322.check models[3]! input19=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input20 : Chunk := ⟨304,
      wordBlock 18 60 0xd4d9b6b496f689d481786b5e992ac1dab266b5c46e244bb1935364d94176b4c77655e15e7891ab1abb40d6e246ce20f3903ced8f5035d447762466e201d07676201e8437a201ea897aa2eb500ad416bc64b846ee500b94073280ccc033360d4a035300d856f6280d9d25d0737610ed501b847757116e10db8836e98ed505b745730abd857b674e ++
      wordBlock 18 4 0xb86adedaacd403515e⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h20 : BetaIrreducible17Modes.m3322.check models[3]! input20=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input21 : Chunk := ⟨308,
      wordBlock 18 60 0xe4083da2149106244194146b4c8cbda34818f68a548195b465a1b9687264859b0b73481cdc4b3902d446f5234d49135364d5b475903d8913648dd9417691a0ed8c54851533455051891a3a638ed8e3ba3940d65d959807a624699a3a66cecc0af3903d40d7511dd521452f61932652869aa273364d4a1859938ca1a5234cc2ba6286d8a1b674e ++
      wordBlock 18 13 0x5da21b6486da21b6aa60adcd8db3676cdbdb3033ce44c52461764834c9⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h21 : BetaIrreducible17Modes.m3322.check models[3]! input21=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input22 : Chunk := ⟨309,
      wordBlock 18 60 0xf694550015b5a3da5cd2173500d540038420e40863a41a10a302e8f18a5a1b9b0b33712ce40b5033d48d3648dd9c483b6315114548517654630619d3a302b8e98e3b6397656601e9891a66ced521433a00ce9035a814bc052f61634058d219320695b8ca023284948da528098a0330adcca033300ccd935300d4c1b6300948d26284d8a13674e ++
      wordBlock 18 2 0x9407a3033⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h22 : BetaIrreducible17Modes.m3322.check models[3]! input22=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input23 : Chunk := ⟨310,
      wordBlock 18 60 0x1b6b039000f6946500196a23da5cd2033485cd4036903da563695b1540463a4968665ac9976526244cdc4756d1d644f601dd921439030ed8c5445153345d9519b3a30ab8ed8e50359765666cece40f3b63d5217601e0ce8033a40d6a035ad8ca023284948da528094a1a6a199aa2f3280ccd835280d4c03611bd8c026a8cd5c47628498a1b668e ++
      wordBlock 18 1 0x23035⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h23 : BetaIrreducible17Modes.m3322.check models[3]! input23=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input24 : Chunk := ⟨311,
      wordBlock 18 60 0xcc0b73485cd40355000e10839020ed843da215e463b618ee863c628f68a5481958c65a1996a265d949807664859b0b66cd5cd2073716ce40b5481d58c45cd518c1a50359807a624699a3a66ced40d754850cd9052f014bd858d01634864c8193273300ccd935286d4c035716d8c0367490d6a4695a8ca1a5cd4cca1b674a98a1b6286d8c1b668e ++
      wordBlock 18 9 0x23035982b6501d0d21435001540069008c2b632f0⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h24 : BetaIrreducible17Modes.m3322.check models[3]! input24=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input25 : Chunk := ⟨312,
      wordBlock 18 60 0xcd41756d6d82ac35010e10839020f6883daa1520455011a40a3c629686e5a89980766c2dcdc4b3749d54076505da4683b63154145d9518c1a3b638ee8e503597656624699b3b302bce40f5035d541766ce0cd8052f014bd858d01634859921932065488ca02528094bc252f698a026a1b9aa266a8bccd835300d4c1b5712d5c5b6280d8c036306 ++
      wordBlock 18 3 0x6da2940773500⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h25 : BetaIrreducible17Modes.m3322.check models[3]! input25=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input26 : Chunk := ⟨313,
      wordBlock 18 60 0xcd403515ed491b5500da56c35010e6483da214910548115324550115e445d9418e906acc8f58a3da29520656d19686e5a89976526c2c9b3533266cd40750730e40c3b631891863668c2ae3b639807a6246cc0af3883ce40c33600ce905992195223280948da528098a026a899aa2f3300ccd935280d4c036280d8c0035a9973535711d9d2b674e ++
      wordBlock 18 7 0x2501e1b6b23033ce98c5d92194025d92⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h26 : BetaIrreducible17Modes.m3322.check models[3]! input26=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input27 : Chunk := ⟨314,
      wordBlock 18 60 0xcd2033485cd41769030e4083da215e445d9418e9065ad1a4086acc1ad323b618ee863da295b465ac99807662449b0aa6c2dcdc4b3902d40cf511bd4d9356d1d5d275903d9c4b695a0ee8c5445154145d958ee8e5035952165d95ce40f5035d447433a00d6a059908ca0232848f2b2528098a033280cca133364d4a03674998a126a8cd8a13674a ++
      wordBlock 18 9 0x6dac9407739130d214384018e8065a88c9826240⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h27 : BetaIrreducible17Modes.m3322.check models[3]! input27=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input28 : Chunk := ⟨315,
      wordBlock 18 58 0xf69456d68ee923da5949033485cd40356d6d82ac38420e40855018f18a5a89cd4073712d5407691a0e40c3b6315114548517654630619b3a30ab8ed8e5d959891a66cece40f3b630ce8033a40d6a035ad14bc058d01634864c81952065498ca02528098a026a899aa2f3360d4c035306d5c4b5716d8c02528498a126a8cd847b6306⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h28 : BetaIrreducible17Modes.m3322.check models[3]! input28=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input29 : Chunk := ⟨316,
      wordBlock 18 60 0xd80b85958194033485cd4036903da56c35010f68855011765063a48cbda3d628f68a5631968665a89976526cad9b34b374ad58c756d1d807764850e40c3b63153345cd519b3a30ab940d6601e99b3b3903d40d75485d807833600ce90599219522328094a02528698a026a899aa2f3300ccd833364d4a035300d8c0367490d6a66accd5c466286 ++
      wordBlock 18 2 0x8c0d46dac⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h29 : BetaIrreducible17Modes.m3322.check models[3]! input29=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

theorem span3322 : BetaIrreducible17Modes.m3322.Ranked models[3]! BetaPrefixes.p331 87 117 :=
  (((((ModeRow.Ranked.leaf (j:=87) (ids:=BetaPrefixes.p331) input0 (by decide +kernel) h0).append ((ModeRow.Ranked.leaf (j:=88) (ids:=BetaPrefixes.p331) input1 (by decide +kernel) h1).append (ModeRow.Ranked.leaf (j:=89) (ids:=BetaPrefixes.p331) input2 (by decide +kernel) h2))).append (((ModeRow.Ranked.leaf (j:=90) (ids:=BetaPrefixes.p331) input3 (by decide +kernel) h3).append (ModeRow.Ranked.leaf (j:=91) (ids:=BetaPrefixes.p331) input4 (by decide +kernel) h4)).append ((ModeRow.Ranked.leaf (j:=92) (ids:=BetaPrefixes.p331) input5 (by decide +kernel) h5).append (ModeRow.Ranked.leaf (j:=93) (ids:=BetaPrefixes.p331) input6 (by decide +kernel) h6)))).append ((((ModeRow.Ranked.leaf (j:=94) (ids:=BetaPrefixes.p331) input7 (by decide +kernel) h7).append (ModeRow.Ranked.leaf (j:=95) (ids:=BetaPrefixes.p331) input8 (by decide +kernel) h8)).append ((ModeRow.Ranked.leaf (j:=96) (ids:=BetaPrefixes.p331) input9 (by decide +kernel) h9).append (ModeRow.Ranked.leaf (j:=97) (ids:=BetaPrefixes.p331) input10 (by decide +kernel) h10))).append (((ModeRow.Ranked.leaf (j:=98) (ids:=BetaPrefixes.p331) input11 (by decide +kernel) h11).append (ModeRow.Ranked.leaf (j:=99) (ids:=BetaPrefixes.p331) input12 (by decide +kernel) h12)).append ((ModeRow.Ranked.leaf (j:=100) (ids:=BetaPrefixes.p331) input13 (by decide +kernel) h13).append (ModeRow.Ranked.leaf (j:=101) (ids:=BetaPrefixes.p331) input14 (by decide +kernel) h14))))).append ((((ModeRow.Ranked.leaf (j:=102) (ids:=BetaPrefixes.p331) input15 (by decide +kernel) h15).append ((ModeRow.Ranked.leaf (j:=103) (ids:=BetaPrefixes.p331) input16 (by decide +kernel) h16).append (ModeRow.Ranked.leaf (j:=104) (ids:=BetaPrefixes.p331) input17 (by decide +kernel) h17))).append (((ModeRow.Ranked.leaf (j:=105) (ids:=BetaPrefixes.p331) input18 (by decide +kernel) h18).append (ModeRow.Ranked.leaf (j:=106) (ids:=BetaPrefixes.p331) input19 (by decide +kernel) h19)).append ((ModeRow.Ranked.leaf (j:=107) (ids:=BetaPrefixes.p331) input20 (by decide +kernel) h20).append (ModeRow.Ranked.leaf (j:=108) (ids:=BetaPrefixes.p331) input21 (by decide +kernel) h21)))).append ((((ModeRow.Ranked.leaf (j:=109) (ids:=BetaPrefixes.p331) input22 (by decide +kernel) h22).append (ModeRow.Ranked.leaf (j:=110) (ids:=BetaPrefixes.p331) input23 (by decide +kernel) h23)).append ((ModeRow.Ranked.leaf (j:=111) (ids:=BetaPrefixes.p331) input24 (by decide +kernel) h24).append (ModeRow.Ranked.leaf (j:=112) (ids:=BetaPrefixes.p331) input25 (by decide +kernel) h25))).append (((ModeRow.Ranked.leaf (j:=113) (ids:=BetaPrefixes.p331) input26 (by decide +kernel) h26).append (ModeRow.Ranked.leaf (j:=114) (ids:=BetaPrefixes.p331) input27 (by decide +kernel) h27)).append ((ModeRow.Ranked.leaf (j:=115) (ids:=BetaPrefixes.p331) input28 (by decide +kernel) h28).append (ModeRow.Ranked.leaf (j:=116) (ids:=BetaPrefixes.p331) input29 (by decide +kernel) h29))))))


end Seven.GateBits.BetaIrreducible17Rows12
