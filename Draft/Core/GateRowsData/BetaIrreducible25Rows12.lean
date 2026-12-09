module

public import Draft.Core.GateRowsData.Suffix31112
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.BetaIrreducible25Modes
public import Draft.Core.GateRowsData.BetaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.BetaIrreducible25Rows12

def input0 : Chunk := ⟨8,
      wordBlock 18 60 0x29684aba4310b5195b498d5281d4b581463651d254d4a848ba12ae86b521cd5888d6223688bd222f58b076423690aa242f6932ad16ae472b5468851a394888532a14cab84c421b1886c6e1d108ac6094a825b589b5c31220c54831b28ca8b32d2d16d6464411cd44765146ca536aa1dac88d822b618ae864daa298c4aa192ae8526314a5624a8b ++
      wordBlock 18 15 0x22d1826d60a6f62ad81199288e922b648ae922d618b59095ac25c40979229460a519⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : BetaIrreducible25Modes.m1570.check models[3]! input0=true := by
  apply ModeRow.check_shared (columns := Suffix31112.fits)
  all_goals decide +kernel

def input1 : Chunk := ⟨10,
      wordBlock 18 60 0x88d9a2b608ad922d60936ac942e258b8a51d29694a6352ac60aba3310acc42d316acc5ad458b9195b46579263549d852c64521cd494b84872122e84aa21c2d888d22235908da4a8892a264cab299d8aa63462a11ca851a21468952221488b84c42131886c6e1d1288c6094a826d70ab6131520ca8b4b6954daa86d722da592d2e4daa268722b19 ++
      wordBlock 18 14 0x90eac95ab29e954c8b86c4e1d138b4622d194664e135884d721b5886d7a1d92⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : BetaIrreducible25Modes.m1570.check models[3]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix31112.fits)
  all_goals decide +kernel

def input2 : Chunk := ⟨14,
      wordBlock 18 60 0x4657926764a075295b4b591474e521cd91ab666499993702b5c9aa729cdca89a446ea4f5a9476c076b1326c4cd45ab91cad51a25468e532b590d666359aaf1703d5c0f672b26915ba7572a15eab59116d649bc52da5640b99a1c66d71a01d680d5aa19700adc03372d2e902ea70b2a01dab696c033b06aecc2ab36a92631518c990aea8476c073 ++
      wordBlock 18 9 0x2955c4b4759b5e6a47694aea9076c42bb16ad162e⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : BetaIrreducible25Modes.m1570.check models[3]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix31112.fits)
  all_goals decide +kernel

def input3 : Chunk := ⟨15,
      wordBlock 18 59 0x1191266c79a01eb10ad2636520cd4873646b19b9468695aba0721c9c87372a229518a744aa11ea9196a518472b54688522214ca8532b598d6683d9c8c872b2a915ba4572a15ba857aad64b052ec54b45b591716463411910464612da551b29901e645799918668719b5c700cdcb4ba407a902ea52a29d94ab696c5a8470b12c65681d5c073⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : BetaIrreducible25Modes.m1570.check models[3]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix31112.fits)
  all_goals decide +kernel

def input4 : Chunk := ⟨16,
      wordBlock 18 60 0xa72b5281d530b5aa64706b69d10b01d6c4c9b133516ae51a39488b532ad90d666359a0f1683d9c0f5703d9cac9a456ea558a9582a561ab582ad61b052ec549b152d16d64644119904765129184b695995868075a9186a865ab196ad65cb4ba407a902ea42ba95a8a7652a01dab696c488b12a11958498c529584b19590ae702adca8b472b1a0f5⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : BetaIrreducible25Modes.m1570.check models[3]! input4=true := by
  apply ModeRow.check_shared (columns := Suffix31112.fits)
  all_goals decide +kernel

def input5 : Chunk := ⟨17,
      wordBlock 18 60 0x498d52636499d929594b1814c2d66649aba4706aaa11ea9182a470a9462ac60b01cac470b1326c4cd45ab9468951a394cad66359a0f6723c9cac872b2a915ca7572a159a9586ad61ab592c549b352916d645c5918d0464411d94476b126f14a4614daa64079911e66d71a01d6a461aa196ad66901ea80752631519c9474a642b9aba1a83d6c4c8 ++
      wordBlock 18 6 0x51ea99b1866c79a01e6a075c035⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : BetaIrreducible25Modes.m1570.check models[3]! input5=true := by
  apply ModeRow.check_shared (columns := Suffix31112.fits)
  all_goals decide +kernel

def input6 : Chunk := ⟨18,
      wordBlock 18 60 0x6686da91d6ad8126354b1812d604b5854c2b642adaa606ae8dc1ada9182a4f0a94651ca851a254888522ad4cab64359a0f6703c9c8f072b21cacaa456ea558a9582a561ab58516d645c5918d04644119184b69546ca536a9911e66441991866561a01d680d5ab19700adc03372d2ea035ab696c1abb1222cdaa465614632519ca911ea8476c548 ++
      wordBlock 18 1 0x14ca9⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : BetaIrreducible25Modes.m1570.check models[3]! input6=true := by
  apply ModeRow.check_shared (columns := Suffix31112.fits)
  all_goals decide +kernel

def input7 : Chunk := ⟨19,
      wordBlock 18 60 0x6ad8291aca50ba95ac458b9195b519d94833521cd494a530ad90ab646b1aa64a7442a119a846ea519b01d91ca851a2146895222148ab532a19ad4683c5c8ca723c9cac972b2a915ba9586ad60ab586ad64464411918476511dac51b294daa64079915e66441991866871a918700cdcb4ba52a29c2cb00cec0abb36a929586ae86c073a457ac548 ++
      wordBlock 18 4 0x72bc9191b6686d9b1b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : BetaIrreducible25Modes.m1570.check models[3]! input7=true := by
  apply ModeRow.check_shared (columns := Suffix31112.fits)
  all_goals decide +kernel

def input8 : Chunk := ⟨20,
      wordBlock 18 60 0x642b591ad6664da8706a981aa646ae91c075702b5c888722a2a11ba9196a51dab192c075b132518a8472b54688522214ca8532b598d266b51a0f172329c8f272b25cacaa4572a159a9566a561ab586ad64b15251990476b126f14b69546f2536a99b5c68075a0356ad65c033a56a29daca8076a035ab696c033b12a12c65518c9474aa81d51cac ++
      wordBlock 18 10 0xa55729d90a90d6c035b16b5281d4a1c14833530b590ac⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h8 : BetaIrreducible25Modes.m1570.check models[3]! input8=true := by
  apply ModeRow.check_shared (columns := Suffix31112.fits)
  all_goals decide +kernel

def input9 : Chunk := ⟨21,
      wordBlock 18 60 0x4656d47495252d90ac642b591ad66e51a1a56a991aba0706b5ca88a93c2a519b01d6ccca51a21468952221488b532a14cab64359c0f6723c1c8f272b21cacaa456ea159a9562a560ab582ad61b052ec54b45b5917164644119184b69546ca51bc9911e66561a9186ac65cb4bab696c4a84b195467266641a075702adca8ba447aa075472b2c548 ++
      wordBlock 18 5 0x2cd4b45c411912536a29cad⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h9 : BetaIrreducible25Modes.m1570.check models[3]! input9=true := by
  apply ModeRow.check_shared (columns := Suffix31112.fits)
  all_goals decide +kernel

def input10 : Chunk := ⟨22,
      wordBlock 18 60 0x498d54c2d6664a9d10a846ea4f5a9466c4cd45ab91cad51a3948885222d4ca8532ad4cad663599ad4683c5a0f6703d5c0f6723c9cac972b2a915ca9566a561ab582ad61b052ec549b352916d6464411d94476b1291851b29901e664419b5c68075a9186a865ab196ad65cb4ba407a902ea52a29daca80d6c488b36a9295851d2990ae6ae85c0ab ++
      wordBlock 18 4 0xb352147aa66c6da81d⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h10 : BetaIrreducible25Modes.m1570.check models[3]! input10=true := by
  apply ModeRow.check_shared (columns := Suffix31112.fits)
  all_goals decide +kernel

def input11 : Chunk := ⟨23,
      wordBlock 18 60 0x4606926354b1814749520cd4c2d6664dc1ada93c2a51dab182c470b132590d6663599ad4683d9aaf1703c9c8c872329cac872b25cacaa4572a561ab586ad64b352916d645c5918d0464411cd4476511dac49bc529184b6954daa644799910664619b5c68075a11d6a461c02ba80d6c02bb00cec1abb30aacdaa518c9467251d29aba1a447aa11d ++
      wordBlock 18 4 0x6686dca33a9696cdad⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h11 : BetaIrreducible25Modes.m1570.check models[3]! input11=true := by
  apply ModeRow.check_shared (columns := Suffix31112.fits)
  all_goals decide +kernel

def input12 : Chunk := ⟨24,
      wordBlock 18 60 0xb16b5162e4656d26764b591474e521cd90ab6664daba3701d9c8737222dca73a446e9d12a846ea519a94751ca851a214888522ad4ca8a456ea15ea9566ad60ab586c54b464612da564079902e645799910664619958668719b5c68075a03568475a9186ac65ab61700adcb4ba407a94a8a70b2a035ab696c0abb1222cc2ab36a91958518c9c073 ++
      wordBlock 18 2 0x6ad8295ad⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h12 : BetaIrreducible25Modes.m1570.check models[3]! input12=true := by
  apply ModeRow.check_shared (columns := Suffix31112.fits)
  all_goals decide +kernel

def input13 : Chunk := ⟨25,
      wordBlock 18 60 0x458b9195b4657926364a1c148335252990ad646b5aa606a98dc0ad721cdc9a8a9196a4f1b13254888522a14ca8532b59ad4683c5aaf172329c8f272b25cacaa456e915ca857aa561ab586ad64b052ec54bb352919904b69546ca51bc9901e668719b5c700cdcb4ba407a902ea52a295a8a72b29d94ab696c033b16a12c6551d2999906ae86a075 ++
      wordBlock 18 2 0xa7642c5ad⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h13 : BetaIrreducible25Modes.m1570.check models[3]! input13=true := by
  apply ModeRow.check_shared (columns := Suffix31112.fits)
  all_goals decide +kernel

def input14 : Chunk := ⟨26,
      wordBlock 18 60 0x460791c2d4a07528704b191482b530b590ac6664daa646ae8dc0ad721c1c888722a1ca8872a269cd5a7456a11ba9196a475a9476c075b1326c4cd462a11cad51a25468e522214ca8532b598d6683d9aaf1703d5c0f672b2516d64664126f14b695a01d68475c033a407a902ea42ba94a8a56a29caca76529daca8076a035b00cd2631472b1a0f5 ++
      wordBlock 18 9 0x11712a52ba9d90a764ac42bb32b6cdab458b9181b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h14 : BetaIrreducible25Modes.m1570.check models[3]! input14=true := by
  apply ModeRow.check_shared (columns := Suffix31112.fits)
  all_goals decide +kernel

def input15 : Chunk := ⟨27,
      wordBlock 18 60 0xb10ad181e498d92c1d518d94670520ad4833521cd4c2d721c9ca7372a269518a7442a076a847aa470a9462ac60ab192c072b1326c4cdb332916ae472b5468951a394cad66359aaf172329cac972b2a915ca7572a15bab59116d645c5918d046441191849bc5902e64579991066871a01d680d5aa1972d2e902ea8076c02b642ba911eb1321a0f5 ++
      wordBlock 18 7 0x14c8d72bc9991a66c619b1e66d79ca33⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h15 : BetaIrreducible25Modes.m1570.check models[3]! input15=true := by
  apply ModeRow.check_shared (columns := Suffix31112.fits)
  all_goals decide +kernel

def input16 : Chunk := ⟨42,
      wordBlock 18 60 0x664c236408d9823a5093d425a51132444cd116ac45ad1252c49aa126ae12ae84b5a223488bd622f68abc62c1d928ce4a89930b64cada81daa11ba93d6a51dab190122e050b8181a0606c181e088d824350a0744232108cc4429110b4483386c6e1d1287456915ca857aad64b052ec54b936aa902ea42ba9c2cab6962a19a83d6a11db01ce915e ++
      wordBlock 18 11 0x28f504ab84273909ce4276b1236c4a9b12b4135c056b4195e⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h16 : BetaIrreducible25Modes.m1570.check models[3]! input16=true := by
  apply ModeRow.check_shared (columns := Suffix31112.fits)
  all_goals decide +kernel

def input17 : Chunk := ⟨43,
      wordBlock 18 59 0x2951e12222a0360a56c45ad1252e22f6932b64ccaa83daa11ea9196c0f6b3328142e0606c181e088d84233120ac483384c5a131e874422b18a456e915ca857aad64b052ec54b0644022600a46042701122044a886d721d9488982227088e822c658b69694a8a56a29caca7652c033b12201990113221c2c90bc2911ea81d6c073b1322915e⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h17 : BetaIrreducible25Modes.m1570.check models[3]! input17=true := by
  apply ModeRow.check_shared (columns := Suffix31112.fits)
  all_goals decide +kernel

def input18 : Chunk := ⟨44,
      wordBlock 18 54 0xb36b4295b1152445ad1252e12d688bda4c2da9466c075b03d6c4c9060782236090d428190a0744236110a6131084c621b1886c6e2b18a456ea159a856ea558b052c14a8064402260089c04270112221d9488982227088e822b618b1962da592d2e902ea42ba95a8a72b29d94a80d6ada5b02aec488065624a8b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h18 : BetaIrreducible25Modes.m1570.check models[3]! input18=true := by
  apply ModeRow.check_shared (columns := Suffix31112.fits)
  all_goals decide +kernel

def input19 : Chunk := ⟨45,
      wordBlock 18 60 0xb12b41394056b023a40a56445a91252849aa8687a1ad4872b622f68b0764a89930b64cad9332a9518a81daa11ea91c2a4f0a9462c072b01dac0f5b03d8121e050b8181e088d8241909074281d110a6131684c7a1b18874421d1288c62915ca7572a159a9566a561ab586ad64064402260089c02918109c21b5c876b22260a40bacdaa1132242f0 ++
      wordBlock 18 10 0xa0d62d18112361d928a9822ba4a42b691acb02b6c4a9⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h19 : BetaIrreducible25Modes.m1570.check models[3]! input19=true := by
  apply ModeRow.check_shared (columns := Suffix31112.fits)
  all_goals decide +kernel

def input20 : Chunk := ⟨46,
      wordBlock 18 60 0x664c48f2126aa12d68686e1c2d88bda42a892a264ccaa435aa470a9466a51db01d8142d06068181b090742435108c84233110b4483384c5a1b1e8744a2b188b476a159a9566a560ab586c54b064402260089c02918109c04488112a2227088d822b598b6964b4b936aa94a8a80d6ada5b00aec0abb06aecc2ab36a8195808bc24a8ba447aa11d ++
      wordBlock 18 4 0x62a044a9122a290ab⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h20 : BetaIrreducible25Modes.m1570.check models[3]! input20=true := by
  apply ModeRow.check_shared (columns := Suffix31112.fits)
  all_goals decide +kernel

def input21 : Chunk := ⟨47,
      wordBlock 18 60 0x6648236608e90295b116a448f284b521ad490aa24a8892a264aca932ae4ccaa81daa119a846ea4f1a9466ac64b01dac0f2b3328122c048b8142e060782234088d8281b120ce131084c621b1886c6e1d10a857aa561ab586c54bb352814a80a460448887652236092d2e4daaa40ba94a8a70b2c02bb02ac195808d804548868724a8b8ac66915e ++
      wordBlock 18 7 0x22da1a40ae90abb12ac135e04e50195b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h21 : BetaIrreducible25Modes.m1570.check models[3]! input21=true := by
  apply ModeRow.check_shared (columns := Suffix31112.fits)
  all_goals decide +kernel

def input22 : Chunk := ⟨48,
      wordBlock 18 60 0x1152445a9123c8494a126a212d4908ce42a890bca4ac9930b64cad9332aa11ba91d6a4f1a9476ac64b01d6ccca050b4181a0606c24350a06c4233110b4483386c6e1d128b476915ca8566ad64b1526cd4a052a02260109c04488112a21b5c87652227088e822b618b1964270936aa94a8a56a29caca7652ada5b06aec488b30a81990930aaa11d ++
      wordBlock 18 8 0x8744e2d64a42b2c035b10b6c4ad08bd02561⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h22 : BetaIrreducible25Modes.m1570.check models[3]! input22=true := by
  apply ModeRow.check_shared (columns := Suffix31112.fits)
  all_goals decide +kernel

def input23 : Chunk := ⟨49,
      wordBlock 18 60 0x8b58694adb36b412d604e5013ac056b418d60656c22f609584454b116b448ca123c8494b88bda42a892a264acaa734aa0f6a847aa475a9466c075b03daccca86c7a1d108744a2b18a8566a558a9582ad61b052c14a80644022600a4604270112221d94889c223a08b1962da592d2e94a8a56a29caca7652ada506640236090bc24a8ba447aa075 ++
      wordBlock 18 8 0x872ac2475112a444ab1222048ab86e522c64⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h23 : BetaIrreducible25Modes.m1570.check models[3]! input23=true := by
  apply ModeRow.check_shared (columns := Suffix31112.fits)
  all_goals decide +kernel

def input24 : Chunk := ⟨50,
      wordBlock 18 60 0x656c199208bd023a40a56c45a9126aa12a886b521cad8735622f590aa242f692a264c2d9332a9cd5a8466a11ba9466c0f504878181e088d824350a0744429110b6131084c621b1886c6e1d10a8566a15ba9586ad61ab592c14bb152ecd4a052a029181122044a8876522b618ae864daaa40ba90aea76529dacb02aecdaa06560454892a2e2b19 ++
      wordBlock 18 5 0x22ba4a42b6c4ad04d601394⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h24 : BetaIrreducible25Modes.m1570.check models[3]! input24=true := by
  apply ModeRow.check_shared (columns := Suffix31112.fits)
  all_goals decide +kernel

def input25 : Chunk := ⟨51,
      wordBlock 18 60 0x84b521a1b88bda4a33a435a9cd0a7442a076a847aa460a91c2a4f0a9476c072b01dac0f606068181b0907424350a06c4232108cc442b110b6131686c621b1b86c7a1d12874562d1da45729d5ca8566a559ab586ad64b352822600a460427086d721d948898222708ad862ba18b6964270936aaa01db00aecdaa0634022f0113224c2aa447ac4c8 ++
      wordBlock 18 10 0xa547a1d138a9801394056b41993116a445ad126a849ab⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h25 : BetaIrreducible25Modes.m1570.check models[3]! input25=true := by
  apply ModeRow.check_shared (columns := Suffix31112.fits)
  all_goals decide +kernel

def input26 : Chunk := ⟨52,
      wordBlock 18 58 0xb153a2ba3a56b4199308d984549116ac45ad126aa2234908ca4a89a81daa119a9476ac64b01d8142c050b8181e088d8241d090d4281b108ca131086c621d108744a1d1588c622d1da456ea561ab582ad61ab59014a80a460448886d722b618b6964daaa407a94a8ab696c033b02aec1abb1222cdaa06560454892a2e4c2aa84762b19⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h26 : BetaIrreducible25Modes.m1570.check models[3]! input26=true := by
  apply ModeRow.check_shared (columns := Suffix31112.fits)
  all_goals decide +kernel

def input27 : Chunk := ⟨53,
      wordBlock 18 60 0xb16b4195a1152445a9123c8494a1252c49a8126aa12d48687a1ad488bd242f292a224aca930ae4ccaa9196a475a93c6ac64b03cac4c9048b0122e050b8181e088d02236120ae915ba856ea15eb052ec54b052a02260089c04270112222260889c223a08ad662b618ae862c658b6964b4b936aa901ea52a295a8a72b2c488066421a1ca7352c073 ++
      wordBlock 18 6 0x8b5924273909da90acb02b6c48d⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h27 : BetaIrreducible25Modes.m1570.check models[3]! input27=true := by
  apply ModeRow.check_shared (columns := Suffix31112.fits)
  all_goals decide +kernel

def input28 : Chunk := ⟨54,
      wordBlock 18 60 0x664c24f5116b449aa126ae12d68687a22f690bda4a3392a264ac9932b6a11ba9196a475a9476ac64b03d6c4c9048b8142e0606c181e088d8281d108c84233110a4442b110b4482b86c6e1d128b47414a8089c042701122044a887652226088e822c658b6964270936aa902ea42ba94a8a56a29caca76529daca8076c02bb06aecc2aa81d6a0f5 ++
      wordBlock 18 5 0x23a3a764ac0adb10b412d6⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h28 : BetaIrreducible25Modes.m1570.check models[3]! input28=true := by
  apply ModeRow.check_shared (columns := Suffix31112.fits)
  all_goals decide +kernel

def input29 : Chunk := ⟨55,
      wordBlock 18 60 0x93d4295b1152c48f21252e1cad8735622f588bda2af18b0764a3392a264ac992b2a4c2b932b69cd0a7442a076a847aa470ab192c072b1334121e060782234088d424350a064281b108cc4236110a4442b110b4482b84c5a131e86c621d12a45729d5ca856ec14b064402260109c22260889c24270a40ba90ae08bc044c8868721c2c8a866915e ++
      wordBlock 18 10 0xa0d6cd4b089d0448d121c2c4a9b12b4195b065782366⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h29 : BetaIrreducible25Modes.m1570.check models[3]! input29=true := by
  apply ModeRow.check_shared (columns := Suffix31112.fits)
  all_goals decide +kernel

theorem span1570 : BetaIrreducible25Modes.m1570.Ranked models[3]! BetaPrefixes.p331 4 34 :=
  (((((ModeRow.Ranked.leaf (j:=4) (ids:=BetaPrefixes.p331) input0 (by decide +kernel) h0).append ((ModeRow.Ranked.leaf (j:=5) (ids:=BetaPrefixes.p331) input1 (by decide +kernel) h1).append (ModeRow.Ranked.leaf (j:=6) (ids:=BetaPrefixes.p331) input2 (by decide +kernel) h2))).append (((ModeRow.Ranked.leaf (j:=7) (ids:=BetaPrefixes.p331) input3 (by decide +kernel) h3).append (ModeRow.Ranked.leaf (j:=8) (ids:=BetaPrefixes.p331) input4 (by decide +kernel) h4)).append ((ModeRow.Ranked.leaf (j:=9) (ids:=BetaPrefixes.p331) input5 (by decide +kernel) h5).append (ModeRow.Ranked.leaf (j:=10) (ids:=BetaPrefixes.p331) input6 (by decide +kernel) h6)))).append ((((ModeRow.Ranked.leaf (j:=11) (ids:=BetaPrefixes.p331) input7 (by decide +kernel) h7).append (ModeRow.Ranked.leaf (j:=12) (ids:=BetaPrefixes.p331) input8 (by decide +kernel) h8)).append ((ModeRow.Ranked.leaf (j:=13) (ids:=BetaPrefixes.p331) input9 (by decide +kernel) h9).append (ModeRow.Ranked.leaf (j:=14) (ids:=BetaPrefixes.p331) input10 (by decide +kernel) h10))).append (((ModeRow.Ranked.leaf (j:=15) (ids:=BetaPrefixes.p331) input11 (by decide +kernel) h11).append (ModeRow.Ranked.leaf (j:=16) (ids:=BetaPrefixes.p331) input12 (by decide +kernel) h12)).append ((ModeRow.Ranked.leaf (j:=17) (ids:=BetaPrefixes.p331) input13 (by decide +kernel) h13).append (ModeRow.Ranked.leaf (j:=18) (ids:=BetaPrefixes.p331) input14 (by decide +kernel) h14))))).append ((((ModeRow.Ranked.leaf (j:=19) (ids:=BetaPrefixes.p331) input15 (by decide +kernel) h15).append ((ModeRow.Ranked.leaf (j:=20) (ids:=BetaPrefixes.p331) input16 (by decide +kernel) h16).append (ModeRow.Ranked.leaf (j:=21) (ids:=BetaPrefixes.p331) input17 (by decide +kernel) h17))).append (((ModeRow.Ranked.leaf (j:=22) (ids:=BetaPrefixes.p331) input18 (by decide +kernel) h18).append (ModeRow.Ranked.leaf (j:=23) (ids:=BetaPrefixes.p331) input19 (by decide +kernel) h19)).append ((ModeRow.Ranked.leaf (j:=24) (ids:=BetaPrefixes.p331) input20 (by decide +kernel) h20).append (ModeRow.Ranked.leaf (j:=25) (ids:=BetaPrefixes.p331) input21 (by decide +kernel) h21)))).append ((((ModeRow.Ranked.leaf (j:=26) (ids:=BetaPrefixes.p331) input22 (by decide +kernel) h22).append (ModeRow.Ranked.leaf (j:=27) (ids:=BetaPrefixes.p331) input23 (by decide +kernel) h23)).append ((ModeRow.Ranked.leaf (j:=28) (ids:=BetaPrefixes.p331) input24 (by decide +kernel) h24).append (ModeRow.Ranked.leaf (j:=29) (ids:=BetaPrefixes.p331) input25 (by decide +kernel) h25))).append (((ModeRow.Ranked.leaf (j:=30) (ids:=BetaPrefixes.p331) input26 (by decide +kernel) h26).append (ModeRow.Ranked.leaf (j:=31) (ids:=BetaPrefixes.p331) input27 (by decide +kernel) h27)).append ((ModeRow.Ranked.leaf (j:=32) (ids:=BetaPrefixes.p331) input28 (by decide +kernel) h28).append (ModeRow.Ranked.leaf (j:=33) (ids:=BetaPrefixes.p331) input29 (by decide +kernel) h29))))))


end Seven.GateBits.BetaIrreducible25Rows12
