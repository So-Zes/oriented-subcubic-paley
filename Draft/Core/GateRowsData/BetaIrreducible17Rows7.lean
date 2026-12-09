module

public import Draft.Core.GateRowsData.Suffix21221
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.BetaIrreducible17Modes
public import Draft.Core.GateRowsData.BetaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.BetaIrreducible17Rows7

def input0 : Chunk := ⟨1,
      wordBlock 18 60 0x72a32915ea5b46a6f2b152116d64606d195b498d9267649bc5281b4a4612c644b5912da5518d94676536a9902e642b591ad66461999266d71a0356a461aa646ad85aba4706b5ca89a446e94a8a734a9daca80d6a076a83daa11bab192c033b01dac0f6b1326cdaa532b1caccab5891cad49bc94689532b598d2683d9a91a703da915ba856ec549 ++
      wordBlock 18 60 0x4664190ab6457994ad66871aa196ac65c4ada56a29712a8bdac1abb0bd9171166865a81a6a56a95a946d712b6152d2d9990712a1ca8ba447a9cd4b1322c6f246469191b466491d124a46d981b66469991b6686d9b1b6a06dab1b6ad8dc035700da95ada70b6a036b00dac4adb16b6cc2db32b51b59498c9295a4b5894c2c652a598d0683d5c274 ++
      wordBlock 18 8 0xb19c91b1b4ac6d942d710b6979271322a672⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : BetaIrreducible17Modes.m3808.check models[3]! input0=true := by
  apply ModeRow.check_shared (columns := Suffix21221.fits)
  all_goals decide +kernel

def input1 : Chunk := ⟨3,
      wordBlock 18 60 0x56b418d20656c199208d9029180a56c427010bd844c91152445ad8686e1b5c876b2223688bda2a1b8ad862da5908da427090bda4a8992b264c2d932b64daaa446e94a8a734a9d12a76b2a076a83daa11bab192ada5b01dac0f6050a4281a108d21b19ab588142d052a4181b0a06c4236110b61b1b8744a2b1b909d2915ba52a6a15bab592ada2 ++
      wordBlock 18 60 0xb02b817910a8644acc0664e102d842b6236088e822636900d69712a72b2c1abb0bd8181a8b18a2d62a56a6cc2cb32b018d006d7023a0113221a1c90bc2911ea81d6a918052b42276109d844ad889da2ba48b1924276a52b695ada70b69cadb00dac4a9b12b6c5adb30b6ccad056a416d106d64295a10bd04b4c8ac664a8c92b32915ea9bcaa91a ++
      wordBlock 18 8 0xb1884a8c883d698d0b19c82a64846b641ad⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : BetaIrreducible17Modes.m3808.check models[3]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix21221.fits)
  all_goals decide +kernel

def input2 : Chunk := ⟨7,
      wordBlock 18 60 0xa80dac036b10b6c4adb16b6ccadc40af102dc80cf2236c89db22f6c99db4035d08db42f6d18db4676652a598d06b689ca8ca5b46ac62b09d2c548c5c4723a0ca46b4b4c642b599926a461aa64702b694a8a744aa076b01dac4c9c446f211bc8d934270d1a25caccab58b179166349a0f66a469c0f6a456e94a9a856ec549c46b723a4d06b74274 ++
      wordBlock 18 60 0x732b29711a99cac74ac6c672ba1d2a31915e652b599586a561ac64a56a29712b06aec276b0bdac5a8c83d7291bd2a259b196a069a95aa50a695a9c99cb4234d0bd19990676b1a0756b695c0ab712a1ca8ba447aa075a89c2ac65b1323111ec64632360d02af4b4b640b5981b6646d995b66c6da0366a06daa1b700d5c036a40ae942da70b6a033 ++
      wordBlock 18 7 0x19cacb19cb2b196b5929792d2b25ac62⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : BetaIrreducible17Modes.m3808.check models[3]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix21221.fits)
  all_goals decide +kernel

def input3 : Chunk := ⟨8,
      wordBlock 18 60 0x89bca2b1992b324c2cc5c471b59c8e83291ad06af4b4c056b418d206460195b109c042f61152445ad8686e1b5c872b61dac888da227088bda2a1b8ad862da5909c242f692b264c2d932b64daac42b7111bc5b5b211bc856f26f1d02b74270d1a2414290a068423486c671791050b4181b088d84236110b61b1b8744a2b1b909d311adc8e934274 ++
      wordBlock 18 60 0x883d41d12846b641adc606f281b070b02d62130ab19900734a102d842b623a0902b7191bc656f2631ca46f295bd18cb468e8b58b2632c99cb423408d804548880d642f092a2f2360ca463474a089d02276109d844ad889da2a648ae922c64909db2274c89db2636c99db42f6d19d815a905b441b5909bc8295a0b68842f412d304dac85b461a19 ++
      wordBlock 18 4 0xb19620750b18a111d⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : BetaIrreducible17Modes.m3808.check models[3]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix21221.fits)
  all_goals decide +kernel

def input4 : Chunk := ⟨10,
      wordBlock 18 60 0xc6d67291ad06af4b4c252a095ad25b5897122686c9b1b26d70a6f12a86cab1b2ad84c42d316b4c6f232d2d16d64606d19184656d1c2d498d926f14a06d295b4b591463651bc94daac40bb10adc446f115bc5b5b211bc856f26f1d02b74689d1bcb4749532b31791299d8a6f22a990c676472b526f24a4694689532b711adc5b471792c9bcb41ad ++
      wordBlock 18 55 0x1236648e8142f4d15209cad332b523a42b19542342446cc4c8466412076d19c8ca8c45e472672d0bd0c632336a9102e4656126314a5614632c52a0c4ad31bd8ca8932b251992473491d1249bd9291b51bdb2274c89db22f6c98db2676d08db4276d0bdb4676268649b192b688cdac46d65281a509d14c2cc52a71711⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : BetaIrreducible17Modes.m3808.check models[3]! input4=true := by
  apply ModeRow.check_shared (columns := Suffix21221.fits)
  all_goals decide +kernel

def input5 : Chunk := ⟨14,
      wordBlock 18 60 0x2d6b4bb612ee90d481358d8d6f135c48e48d39400eb1b3ad7138404f0b53c644f6a9567655bc5584059b2967495a06d68408c99a32808f2b63daa948da527494a0252f69734a5d94989126a1b9aa266b5c2e98cd4454e20d668e9745663062d100ba642ed8cd440359d8e6ce4e2013cad57655668959b3968808ed8e53009744a5d9598c026b1b ++
      wordBlock 18 57 0xdcd54ee8e674e3a06952348d0a4d8d24ce9265493610d328699414d9923ab3132644cd9157915a5623d6294bc0e74e573563ba32d0a4b5a92e408d7114f18962445a069695a948d252f4952066a8c9ab30bb6439b24eac93ad6d56f6573495d9259b263d648f6b65d9235414e4454e10d58835891a330698a18b42d2d2a4b500⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : BetaIrreducible17Modes.m3808.check models[3]! input5=true := by
  apply ModeRow.check_shared (columns := Suffix21221.fits)
  all_goals decide +kernel

def input6 : Chunk := ⟨15,
      wordBlock 18 60 0x7ab32bd62b5116e11eb9b3938404e4093c644f5913daa559d956f15610159135765167496c6b5b8406e409ba646ed85bba4740cdd07676101d88078075e8807a469ea89ac0bab440ad402bdaab40ced076b5102d481b5402dcd2b7652e01db846ee440b9326e50059a39d0f5b857938804f2b55d9559a25688076349e01eb40d6d485b856ee549 ++
      wordBlock 18 60 0xb5e453ba3548d16b1b6d0b6b5a84e98d6a8c7511533644f0b157115ad6de81aad0a6b5a9ba1015cd557456b1abb95213c2a4f189563159d29681a5a5696b5c6d2a5b8426ee85d4817610dd99379235ea8cb41ced501b5bc6e6ca55bd95992573495d126ed91d9107a461eb1bad2a2b5adb5202dd924e10d3b6359d39ba636ee8dd07575215e246 ++
      wordBlock 18 2 0x5a865b429⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : BetaIrreducible17Modes.m3808.check models[3]! input6=true := by
  apply ModeRow.check_shared (columns := Suffix21221.fits)
  all_goals decide +kernel

def input7 : Chunk := ⟨17,
      wordBlock 18 60 0xed8c52341a06a302b940d6601e98a1ab903af58ad075b7356e6ce0c99833640d2a43902149d054811634859131664862441923464c98c99a32808ed863cad8f6aa5236949d25cd297652624498a026a1b9ad72b440ad402bc64b40ced0f6b5102d481b734add12b7652e01d974566306b8578342d1a06e33008ed8e53009765663009ac6ee549 ++
      wordBlock 18 59 0x6acc0e99231adae202d880ba20250f598476e95a0ee9058431911469588ee863c2cac2bab429ad6a6b900ba102e9180e10c544518a1a3ba3ac2aee5480d6a43b611664c695a1ad72328694bd2601d9aa326accae40ad073b644edcd4b9416e91a0e10039001520058401620059101644864881a1023ba48f5925270af2b6bdadb76483429⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : BetaIrreducible17Modes.m3808.check models[3]! input7=true := by
  apply ModeRow.check_shared (columns := Suffix21221.fits)
  all_goals decide +kernel

def input8 : Chunk := ⟨21,
      wordBlock 18 60 0x6ed85d03376101d8807644de01d7a201e91a7aa25eb5cac0bab440ad2a6bc64af6aad033b41dad440b5206d500b734add12b7652e01db9102e48dcc0bb3266ccc035033d4c0356f1d5c4b601dd846f6244d8a036300d9a2766cad9d25d0f5b857b31ab6c0adbb63740d5d0f676349e01eac0aed035b807ae15bb9527302bcc6b733a4d40d7601e ++
      wordBlock 18 42 0x6f58ad791dab31e95aad6a752f476341e15eac6aee548cce8350f56c2b9b842b41ced501d847762847a461e95bb520352f6d59db62406e20dd48577656b903b5116dcd5b891ae6cece40f3b63d8c1b674e6c0b9b0ad6e101b8806e409ba64⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h8 : BetaIrreducible17Modes.m3808.check models[3]! input8=true := by
  apply ModeRow.check_shared (columns := Suffix21221.fits)
  all_goals decide +kernel

def input9 : Chunk := ⟨22,
      wordBlock 18 60 0xd5bdb62400d0a452341765466ce1a06a302b9735666cecc2af3903d52175791d847b6286d9d3832660cd9035ad0e40854811634864c919524695b8c99a32808ed863c2d8f6aa527494a025cd2989133266cca035033d49d356f1d5c4b601dd89136280d9a2766cad9d265d1598c18342d148d854851891a33008ed8e624698c026b1bcc0af33a4 ++
      wordBlock 18 52 0xda0683d621744a31adda06e50f5984773883154045cd2176486505195223ba1d48d356311541463068ee8e6b19d43d433660d6a43daa14bd064cd8c0ba328694bd26acccca1b6284d9d2834401510055001610058801910065001a10068801a4623a648ee923d648f6b65270cc9835270d58db5676⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h9 : BetaIrreducible17Modes.m3808.check models[3]! input9=true := by
  apply ModeRow.check_shared (columns := Suffix21221.fits)
  all_goals decide +kernel

theorem span3808 : BetaIrreducible17Modes.m3808.Ranked models[3]! BetaPrefixes.p33 1 11 :=
  ((((ModeRow.Ranked.leaf (j:=1) (ids:=BetaPrefixes.p33) input0 (by decide +kernel) h0).append (ModeRow.Ranked.leaf (j:=2) (ids:=BetaPrefixes.p33) input1 (by decide +kernel) h1)).append ((ModeRow.Ranked.leaf (j:=3) (ids:=BetaPrefixes.p33) input2 (by decide +kernel) h2).append ((ModeRow.Ranked.leaf (j:=4) (ids:=BetaPrefixes.p33) input3 (by decide +kernel) h3).append (ModeRow.Ranked.leaf (j:=5) (ids:=BetaPrefixes.p33) input4 (by decide +kernel) h4)))).append (((ModeRow.Ranked.leaf (j:=6) (ids:=BetaPrefixes.p33) input5 (by decide +kernel) h5).append (ModeRow.Ranked.leaf (j:=7) (ids:=BetaPrefixes.p33) input6 (by decide +kernel) h6)).append ((ModeRow.Ranked.leaf (j:=8) (ids:=BetaPrefixes.p33) input7 (by decide +kernel) h7).append ((ModeRow.Ranked.leaf (j:=9) (ids:=BetaPrefixes.p33) input8 (by decide +kernel) h8).append (ModeRow.Ranked.leaf (j:=10) (ids:=BetaPrefixes.p33) input9 (by decide +kernel) h9)))))


end Seven.GateBits.BetaIrreducible17Rows7
