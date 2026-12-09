module

public import Draft.Core.GateRowsData.Suffix32111
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.BetaIrreducible0Modes
public import Draft.Core.GateRowsData.BetaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.BetaIrreducible0Rows11

def input0 : Chunk := ⟨239,
      wordBlock 18 60 0x8f6b2521e9ad666b5bad0b6b840af0b6d840b9182e840ba40c34a90e3c839020e64856d116bc463a418eb065a5196b469928cbda36818ed8656d197112601d98912b702af6aad6d1b644eec640e40c3b638ed8e5035988bad035b7216e066b991835a51634a32808caa23c8594a0252d698a02b440af112d440b9100539496bc6b066bb1125c85 ++
      wordBlock 18 9 0x3913ac0ced01d149c058701644068801a4006903⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : BetaIrreducible0Modes.m3348.check models[3]! input0=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input1 : Chunk := ⟨240,
      wordBlock 18 60 0x943da5246ad216b840b6102e8400e40852441556459031652c65a5196b4691a1ad3232668f6aa5a1b96a265c44982366b5caf6aae8cabb19039031891866ce8c0ae60ce988bab02bae40ed435b5216dc850ce9035a58ca0232a88f216528098a026a89ad182bc64b41dad440b9102e5180d58454f11a32a3a8196a066c85b7112ec4497216e0ce ++
      wordBlock 18 11 0x36f2ac0cc34850e20052461640069031a460691b8cd923d64⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : BetaIrreducible0Modes.m3348.check models[3]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input2 : Chunk := ⟨241,
      wordBlock 18 60 0xb591ad840b6442e840ba40037610de8838f20e6483da21644c5ad116e506244196b469921ad3232f68daa63ac98f68a568198236b02eac3dab4a9ad3c6b666ae40abccaaf44ad033b5b46d903b7192ec64bb34839030ed8c62468ed8e5035972365d959833a62d699b3ab02bb7656e246b991858f219326328094a02dcd214e525ad19b236e0ce ++
      wordBlock 18 8 0x998bab0331491858801640069001a40ed240⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : BetaIrreducible0Modes.m3348.check models[3]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input3 : Chunk := ⟨242,
      wordBlock 18 60 0xb6102d870b63cae840ba40c34810e3c852741532455491556459031652c595b1ad3232d68cbda3cd295bc65a449a9126b4c9ad72b0d6ae40abcd2b640ee41db9236e8cabb076ecd20e40c54851891a5c1d9807ab113b5216dd95b891ae64614b5864c98ca02523694a0252d694bda5cd298a026a89ad102d0d6b5102e4c90e6a853941a32a3a81 ++
      wordBlock 18 15 0x236f296d2eb6f2ae3ca602eb80b859101a40069038c2b632408d2166b4bad216b840⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : BetaIrreducible0Modes.m3348.check models[3]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input4 : Chunk := ⟨243,
      wordBlock 18 60 0xba40c37a20e4083da214d7053a415564590316b445af116e506b4c1b53232f68d2063cca8f68a548196e526a449ad326b5c9b34ab902af32abcd2b40ced4c9b640edc64b9216e6cabb192ecd20e40c394b0ed8e3b63972365d9599b3ad485b7656e066b9b3864c91952465591a52c695bad102bc64b5102e440b94023a8196a065ad19b32ab066 ++
      wordBlock 18 15 0x25b5b96d725b648ed2eb033b407438801a10069001a40c69181a46eb840b6102e840⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : BetaIrreducible0Modes.m3348.check models[3]! input4=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input5 : Chunk := ⟨244,
      wordBlock 18 60 0x1a46e32609ad2ed6d20dd8437a216b445b941969465ad1a64869aa1ad323ac98f68a5d94ac35ab4a9ad99abcd2b9b2aec8d0ed8c55a51891866ce8ed8e5c1d9807a622eac0aed485b7216e01eb9b3833640ceb035a50d6b459928ca0232a894a025cd298a026a89ad102bc44b435ad440b734ae44096b466c85af40ad113b7112ec44bb32a5c85 ++
      wordBlock 18 7 0x25b64b406c33000d2003500154006918⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : BetaIrreducible0Modes.m3348.check models[3]! input5=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input6 : Chunk := ⟨245,
      wordBlock 18 60 0xb9182e8400e3c839020e64854c91552455591644c594b18eb065a5196b469921ad3232d68cbda3da294e5256d195bc65ac9971126b4c9b112b646adc0abdaab5b46d6f1b9076e8cabb192ec850e40c394b1891a622eae40edc850cd9035a514b5858f28caa23c8594a0262809aa06b460af192d440b9100356114e5068ca8ea065a81bb1125c85 ++
      wordBlock 18 13 0x2b6f2ae3c859101a40c69188cd926b4bad0b6b840af0b6d840b61c2d8d2⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : BetaIrreducible0Modes.m3348.check models[3]! input6=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input7 : Chunk := ⟨246,
      wordBlock 18 60 0x1a10069031a462d840ba102e903ba46037610de8839020f68855591640c5ad116e505d94196b46d4c8d20634a98f34a3da2952065b9497652608d9a9126b5cac0bab0f6ad2a6b902af32ad033b5b46d903b7192ecd20e40c3b63176563b63940d65d959833ab02bb5216dd9519324694bad102d440b734ae4401a32a3a8196b466c8d9b32ae0ce ++
      wordBlock 18 7 0x230f696d72508d998bab0330e1005880⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : BetaIrreducible0Modes.m3348.check models[3]! input7=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input8 : Chunk := ⟨247,
      wordBlock 18 60 0xb6102d870b63cae840ba40c37610de8838f20e4083da2149d059031644c595b16b445b941a64869aa1ad3232f68da063ac98f68a524495a0656f1989126b4c9b0b66d5cac35ab246ae40adc64b8076e244b9b2ae702bb192ec8d0e40c3b631891862d68ed8e5c1d97236b02bac44ed19514b5a328094a0252f69734a62809aa26d0d696b46ecca ++
      wordBlock 18 15 0x2b6f2ae3ca5195980bae02e1491858801a40069031a4606ac99ad2eb240ae102d310⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h8 : BetaIrreducible0Modes.m3348.check models[3]! input8=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input9 : Chunk := ⟨248,
      wordBlock 18 60 0x9ad6eb485b6102d910ba102e9030e408535c14d9055591644c5af11a6486b4c8c8da32f68d20654819686e5a449ad326c2d9b34ab902b5326d903b7652e485ba32aecd20e40c394b0ed8c5d958c0ae3a338ed8e5c1d97656b02bb5216e0660cd9064c9195663cad9734ab440b435ad440b734ae440b946039aa1a32a3a8196a065af1ac19a621e ++
      wordBlock 18 17 0x6dac96d725b649b6b2edac8ed2e602e9835ab033b80b838801644069001a40c69188d2166488⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h9 : BetaIrreducible0Modes.m3348.check models[3]! input9=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input10 : Chunk := ⟨249,
      wordBlock 18 60 0xd4003ba41491865001ab266b5b0de885ad116bc45b94196946b4c8cbda3a898eb265d949ad32b4a9af32ad11bb5b46e6cabb2343b631891866ce8e8ce3b63940d65c8d988ba66ceb40d6dc85b7656e066b9b3833a40d69632808caa23c2d8f216528094bda5cd298a026a1b9aa26b440b5102dcd2b91025ad19b216b066af40aec44bb32a5c85 ++
      wordBlock 18 8 0x16c4c6b94b406eec2dac0ced01d0cc003480⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h10 : BetaIrreducible0Modes.m3348.check models[3]! input10=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input11 : Chunk := ⟨250,
      wordBlock 18 60 0xd40059101a46230ad8cd9250d695bdab485ad69432661644c595b1969465ad1a46869921a6aa32668daa65c4497652608d9b572b0f6b40cee48db9b2aec64152145d951891866ce9807a60ce99b3ab02bac44ed485b721435a51664a32808f216528098a02b460af112d076b435ad440b910035610e6a854f19b216d4f1b7112ec4497216e0ce ++
      wordBlock 18 12 0xdbca6364b406e508d9835a662eac0cc32600ca0033000d2003485⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h11 : BetaIrreducible0Modes.m3348.check models[3]! input11=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input12 : Chunk := ⟨251,
      wordBlock 18 60 0xb491ad646b6102d8d2ba102e900ba40c38f20e408399215b4459131891065ad1a64a32f68d2a6362e8daa63b6194912568198236648d99b2a6b5cac99ab4a9ad326b4f1ae40ad033b644ee244b9236e7020e40c3b631891862d68e8ce3b63940d660ce99b3ab02bb819ae2460cd9035ad1664864c98ca02528094b5ad470153c65af1ac19ae0ce ++
      wordBlock 18 18 0xad0d6b8d2b90b6662eac0ced01d149185840161c058801640059101a40069038c2b6521eae102d240⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h12 : BetaIrreducible0Modes.m3348.check models[3]! input12=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input13 : Chunk := ⟨294,
      wordBlock 18 60 0x7852de8a8ac696b470b9222e918cc98350d6d4c61e1ad7a649e9aa7a992b0f6ac99ab4c9ad3c6bd12b7653362ed456f5274d4d735364d9b29b1636ed8dd1a57819ab113b4656e0d6cc52f508dd8339b0ad6e2a1ba64741d9d992b41dad470b744ae11bb932730adccd93611bd8c6366896c199b9aab444ed4f1cdaa7608dd8d71d195b833b3163 ++
      wordBlock 18 25 0x1e82bad0d7521e7656ddb59796b6b2f6b406ee5adbb6b33236ccbdb36f2d656f602d6c0cdba33780bab033b4076dc1dd4077602ed98b9d910⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h13 : BetaIrreducible0Modes.m3348.check models[3]! input13=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input14 : Chunk := ⟨295,
      wordBlock 18 60 0xb918352d6da40f6b596c919bdaa768cdeba47b112b0f6ac99ab702af6aad274b5b46d6f1bb1933561ced87515bd4d735364d8911b1636e40dbb63740d5d48577215e066b40d6dc85b819ae646d40d5b1a56e101b8806e991d840761c1d88076649e840ad402d076b5402e11bb9102e500cca0332a8d856f6280d8c636681af40aec44d5a073163 ++
      wordBlock 18 13 0x1e3acadb5ab712b9696e5adbb6b35af1b4077622e6d695d246b4b5ad712⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h14 : BetaIrreducible0Modes.m3348.check models[3]! input14=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input15 : Chunk := ⟨297,
      wordBlock 18 60 0xb4c42d712d4b5b69036f689e1ad7a649eb4cac3dab4c9ad3c6b702af68ad6d1b644ee244b9b2aec64cdc4b3b61dad31b9036ed8ddd957891ab02bcc0af3903ced8f5035d423760ced9b39b0ad6e101ba64741d9d840761c1d88076649e8407a201ea89af192d076cca033300d4a035300d852f6280d8c03668976e51e08db53c6eccad5a06e0ce ++
      wordBlock 18 10 0x7b696b7aab96b5b833ac0cee6d674919e14bb491ad2d6⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h15 : BetaIrreducible0Modes.m3348.check models[3]! input15=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input16 : Chunk := ⟨301,
      wordBlock 18 60 0xb5bdad712ba40f3485d4bdb5636da52f6b4bdad676b5b6c999d83376a25dc4479235ec447b216b702b5326d913b9c0aec64cea075a81d9237691a77216e246b991b3903cec0db8406e201d840761c1d88076649e8407a222b460ad402bc64b5102d500b740ae440b9326e500b94633280ccaa33364d4a036280d9a05ba8176a05ea44af40b5681 ++
      wordBlock 18 14 0x76d65eda5adc4aedaccdbcb5b4b6d695bda56f6b1d2467a56eb5adb4b5ad6d6⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h16 : BetaIrreducible0Modes.m3348.check models[3]! input16=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input17 : Chunk := ⟨302,
      wordBlock 18 60 0xcd2176888da40dbda277651e1adad326b4f1af68ad6d1bb192ed12ce40b3b61d5b475a81d6c4f6485da46b6b4cdad71b02b6ed8dd48577656b02bae40ed485b7657314bce40f3b63d40d7508dd521760ced9b39b0ad6e101b8806e911d07676101d8807a101e8887aa05ea89ad102bc64b41dad470b5402dcd2b9102e500cc2b7614b7a912e0ce ++
      wordBlock 18 14 0x7b696b7a2adeab30f6d6d675b5cb5076e6d66d215e94b7a56ed6d6b5c4ae903⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h17 : BetaIrreducible0Modes.m3348.check models[3]! input17=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input18 : Chunk := ⟨304,
      wordBlock 18 60 0x6d215e94bac696e903d4bdb6888da40f694b6ed86bdaab5326e902cd2073902cea07515bd4d735364d52075903d6a076b4c6c58dbb036ed8de066ac44eb903b4656d485d40d5b0ad6c695b8406e201b8a86e991d84076201d9927a101e888ad102b500b41dad0d6b43dad500b744ae11bb9102e4c9b9403611b6e6a9ea44b444f635c746573163 ++
      wordBlock 18 9 0x3521e76d6732f6d6d2edc1db80bb3b4bd80bb60d6⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h18 : BetaIrreducible0Modes.m3348.check models[3]! input18=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input19 : Chunk := ⟨308,
      wordBlock 18 60 0x8c98234a88ee92521e992233260ce2a35318d59db5910d922032f60d32434f10d5243daa14d7053641656c63a4196b469928c8da32f68f6aa5a1b982366c2d9b5733749d456f5274d4d735364d5a275749d644f691a0ed8c5d9519b3a302b8e8ce3b63950d65c1d9833a66cecc44f5035d423435add9a276749153c65a33d444f635c9887b3163 ++
      wordBlock 18 28 0x14c623435d487b68a80dbc85b591b6506daa1b6b2363696d665b5b9ae926daccd8db36f6d80b65195980ba662ece44f501dd80bb662e0c98034ad164406318⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h19 : BetaIrreducible0Modes.m3348.check models[3]! input19=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input20 : Chunk := ⟨309,
      wordBlock 18 60 0x9487b5246d58db64800f68863a418eb065a5196b63da294e5256d19686e5a74971126b5c9b1133712d456f56f1d807762440e40c3b6315694624618b5a5035988bb66460cd9052d61634a32808caa23c8594a0252d698a026a1bcca033300ccd935280d4c035310d5c4b6280d8c03668114e525a339b2173681cdc0b5681d8d736702972173163 ++
      wordBlock 18 10 0x8c697521ed88b835001540063181940069038c9823ba4⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h20 : BetaIrreducible0Modes.m3348.check models[3]! input20=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input21 : Chunk := ⟨310,
      wordBlock 18 60 0xda56c34c90d3c439020f6883daa15564594b18e9063ac1969465ad1ad306b5c8eb263da29686e5a89971126c44cd8bb5481d5a275749d6a076485da46839031521455a51891866ce8c0ae50359833a622e99b3b302bce40f508d0cd9033a40d69632808caa23cad94a0262809aa273280ccc033364d4c03614bd8c0367490d58454f196a065c85 ++
      wordBlock 18 14 0x174086d028c0cc34851491855001940065189491b3485cd4035246d9403694b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h21 : BetaIrreducible0Modes.m3348.check models[3]! input21=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input22 : Chunk := ⟨311,
      wordBlock 18 60 0x949035246da40c34c90d3c439020f6885ad116e5065ad1a40869921ad306cca8c0ba3ad18f68a568196a265d94982366244cdc4b5749d644c39030ed8c5d951891862d619b3a302b8ed8e5d9599b3b302bcc52f3903d833852d61634864c9195263280948da52809734a62809aa273280d4c035310d5c0b614bd8c0054f196b466c8dcdc0b3761 ++
      wordBlock 18 8 0x9ae523033980ba662e149185310162023240⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h22 : BetaIrreducible0Modes.m3348.check models[3]! input22=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input23 : Chunk := ⟨312,
      wordBlock 18 60 0xda52f695b0cb5834c90e34838f20f6a854c915524555918e5232368cb5a3cd295bc65a1b969125a8997652601d9a9126b4c9b5733712d644f5a81da46b6b5c0e40c5d951891a302b970773113ce40f3b03d5217601e14b5852f6163c864c919524694b8ca02528094b5a5cd298a026a89cc2b73280d4a035310d5c0b6280d8c023a8196a073702 ++
      wordBlock 18 17 0x6dac8dbca6dac980bb602e0d40055001940065181a40e32408d2173485cd4035636d92236918⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h23 : BetaIrreducible0Modes.m3348.check models[3]! input23=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input24 : Chunk := ⟨313,
      wordBlock 18 60 0xda403694bdac0c32f60d3243da215324555915b445af116e5063a41ad306d4c8c8da32f68eb463cd2952065a4496e525d949a9126cd2cc99b3712ce40b5274d4d735364d52075749d640f6485da468394b0ed8c5485176563a338ed8e50359723666cece40f66ce14bd864c919564694b1a56e6a1b9aa0767491a32a3a8196a065ad19887b3163 ++
      wordBlock 18 13 0x231a5d48786d940d40055001940068401a40e3ba4992233480cd4036500⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h24 : BetaIrreducible0Modes.m3348.check models[3]! input24=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input25 : Chunk := ⟨314,
      wordBlock 18 60 0x8c9823ba4cd2173500da56c37610de8856d116b445b941765063a418eb065a5196b469aa1ad306cca8c99a3a898f68a5b9497652601d9b113322ecdc4b3749d5d275761d644f6485d9c4b6b4c0ed8c5485156945d9519b3a302b8ed8e5c1d9807a622e99b3b3b630ceb035a58ca02528098a033280ccaa33300d4a035300d8c03674996b475113 ++
      wordBlock 18 9 0x6d9494657501dd80bb622e0d4005246154006500⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h25 : BetaIrreducible0Modes.m3348.check models[3]! input25=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input26 : Chunk := ⟨315,
      wordBlock 18 60 0xda52c38f20e6483da21532455591652c63a418eb065a5196b46b4c8c8da32f68f68a539495b465a8997112648d9ad326b5c9b113322ecdc4b5a81d8d93691a0e52c55a51891862d6988bb3b03d521766460cd9052d61956632a88f216528094b5a62809a86e6a89ccc033364d4a035310d5c0b63000d58453941a32a322e8ea065a81cdc0b6702 ++
      wordBlock 18 10 0xd40055001940065181a40e326095bcb3485d58db6518⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h26 : BetaIrreducible0Modes.m3348.check models[3]! input26=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input27 : Chunk := ⟨316,
      wordBlock 18 60 0xd64036500da403694bdac0c34c90d3c43da21556456d116b445b941765065ad1ad306b5c1b3286d4c8eb463da29520656f19686e5a4496a265b9497652608d992166a449b34b3666cdc4b3902d5d275903d6c4f6485da46839030ed8c548517656302b8ed8e54359833b3903d521464c99a86e6a819aa27614bd9d2454f11a32a3a8196a065ad1 ++
      wordBlock 18 17 0x6d948c0db30368c0ce602e998b834400e20055001946068401a40e3480992233480cd2175880⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h27 : BetaIrreducible0Modes.m3348.check models[3]! input27=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input28 : Chunk := ⟨317,
      wordBlock 18 60 0x14c0053101620063008c9023ba4d491b69030cb5839020f6885ad116e5063941a64869aa1ad306cca1b57232368eb463da295bc73712d5d875913d82b7691adad303b6317654624619b3a302b8ed8e5c1d97236601e99b3b3903ced8f601e14bd858d2163ca328094a0262809aa2730adcca035300d5c0b615bd8c025ad1cda073702cdd875113 ++
      wordBlock 18 9 0x6da51b6b26dac94656602ed4077602e0cc005246⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h28 : BetaIrreducible0Modes.m3348.check models[3]! input28=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input29 : Chunk := ⟨318,
      wordBlock 18 60 0xcd2033485cd4035236d4c635910d92236900da40c32f60d3243daa15524555918e906b4c8c0ba32368cbda3ac98f6aa5481969126b4c9b34b3066cc99b3902d458f5274d4d735364d52075903d9237691adad30394b0ed8c548517656302b8e8ce3b63970765d95ce40f621e0ce9058d21952465591a56e52f69aa07615b1a32a5a819887b3163 ++
      wordBlock 18 19 0x3521e1b6506dac982b66dac94656602ed80b835001540059101910065001946069038d20234859487a6488⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h29 : BetaIrreducible0Modes.m3348.check models[3]! input29=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

theorem span3348 : BetaIrreducible0Modes.m3348.Ranked models[3]! BetaPrefixes.p331 89 119 :=
  (((((ModeRow.Ranked.leaf (j:=89) (ids:=BetaPrefixes.p331) input0 (by decide +kernel) h0).append ((ModeRow.Ranked.leaf (j:=90) (ids:=BetaPrefixes.p331) input1 (by decide +kernel) h1).append (ModeRow.Ranked.leaf (j:=91) (ids:=BetaPrefixes.p331) input2 (by decide +kernel) h2))).append (((ModeRow.Ranked.leaf (j:=92) (ids:=BetaPrefixes.p331) input3 (by decide +kernel) h3).append (ModeRow.Ranked.leaf (j:=93) (ids:=BetaPrefixes.p331) input4 (by decide +kernel) h4)).append ((ModeRow.Ranked.leaf (j:=94) (ids:=BetaPrefixes.p331) input5 (by decide +kernel) h5).append (ModeRow.Ranked.leaf (j:=95) (ids:=BetaPrefixes.p331) input6 (by decide +kernel) h6)))).append ((((ModeRow.Ranked.leaf (j:=96) (ids:=BetaPrefixes.p331) input7 (by decide +kernel) h7).append (ModeRow.Ranked.leaf (j:=97) (ids:=BetaPrefixes.p331) input8 (by decide +kernel) h8)).append ((ModeRow.Ranked.leaf (j:=98) (ids:=BetaPrefixes.p331) input9 (by decide +kernel) h9).append (ModeRow.Ranked.leaf (j:=99) (ids:=BetaPrefixes.p331) input10 (by decide +kernel) h10))).append (((ModeRow.Ranked.leaf (j:=100) (ids:=BetaPrefixes.p331) input11 (by decide +kernel) h11).append (ModeRow.Ranked.leaf (j:=101) (ids:=BetaPrefixes.p331) input12 (by decide +kernel) h12)).append ((ModeRow.Ranked.leaf (j:=102) (ids:=BetaPrefixes.p331) input13 (by decide +kernel) h13).append (ModeRow.Ranked.leaf (j:=103) (ids:=BetaPrefixes.p331) input14 (by decide +kernel) h14))))).append ((((ModeRow.Ranked.leaf (j:=104) (ids:=BetaPrefixes.p331) input15 (by decide +kernel) h15).append ((ModeRow.Ranked.leaf (j:=105) (ids:=BetaPrefixes.p331) input16 (by decide +kernel) h16).append (ModeRow.Ranked.leaf (j:=106) (ids:=BetaPrefixes.p331) input17 (by decide +kernel) h17))).append (((ModeRow.Ranked.leaf (j:=107) (ids:=BetaPrefixes.p331) input18 (by decide +kernel) h18).append (ModeRow.Ranked.leaf (j:=108) (ids:=BetaPrefixes.p331) input19 (by decide +kernel) h19)).append ((ModeRow.Ranked.leaf (j:=109) (ids:=BetaPrefixes.p331) input20 (by decide +kernel) h20).append (ModeRow.Ranked.leaf (j:=110) (ids:=BetaPrefixes.p331) input21 (by decide +kernel) h21)))).append ((((ModeRow.Ranked.leaf (j:=111) (ids:=BetaPrefixes.p331) input22 (by decide +kernel) h22).append (ModeRow.Ranked.leaf (j:=112) (ids:=BetaPrefixes.p331) input23 (by decide +kernel) h23)).append ((ModeRow.Ranked.leaf (j:=113) (ids:=BetaPrefixes.p331) input24 (by decide +kernel) h24).append (ModeRow.Ranked.leaf (j:=114) (ids:=BetaPrefixes.p331) input25 (by decide +kernel) h25))).append (((ModeRow.Ranked.leaf (j:=115) (ids:=BetaPrefixes.p331) input26 (by decide +kernel) h26).append (ModeRow.Ranked.leaf (j:=116) (ids:=BetaPrefixes.p331) input27 (by decide +kernel) h27)).append ((ModeRow.Ranked.leaf (j:=117) (ids:=BetaPrefixes.p331) input28 (by decide +kernel) h28).append (ModeRow.Ranked.leaf (j:=118) (ids:=BetaPrefixes.p331) input29 (by decide +kernel) h29))))))


end Seven.GateBits.BetaIrreducible0Rows11
