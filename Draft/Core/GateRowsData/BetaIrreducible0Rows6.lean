module

public import Draft.Core.GateRowsData.Suffix21212
public import Draft.Core.GateRowsData.Suffix21221
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.BetaIrreducible0Modes
public import Draft.Core.GateRowsData.BetaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.BetaIrreducible0Rows6

def input0 : Chunk := ⟨8,
      wordBlock 18 60 0x48b8155905b44241d09bc828f20b688483312d304dac84c4214a986b4626f2c4e5313acc6d6721a5ca46b47aa0634819100656c2364113244549116b61cad8734a1d9488bda2a1b8ad86427090bda4a8992d2e4c2d932b64daac42b7111bc846f2364d02b74689d1b2b46f2d1d2727a2050b4181b088d84236109d0442d86c6e1d128ac6f4274 ++
      wordBlock 18 60 0x91c02d64842b61b94883da4035902b640f6912b646f692bc7122ec646f195bca56c1c2d098d8422e130b6111b86c4e211b90eb319920765024f109584494b136aa122e880d6402b90aa32761ca46342a8d2d2c2264089982274089da22648899a227488e922ba48b19320f6c88db2266c89d32276c8bdb2636c99db40f6d08db42f6d18db4676 ++
      wordBlock 18 6 0xca0ce41ad919db181bca06c4d4c⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : BetaIrreducible0Modes.m3834.check models[3]! input0=true := by
  apply ModeRow.check_shared (columns := Suffix21221.fits)
  all_goals decide +kernel

def input1 : Chunk := ⟨10,
      wordBlock 18 60 0x336b14888c4e5313acc6d6721a5ca46b47aad2d30942d256b496d625c489a1b26c6ca6f12a86cab1b2ad84aba4316b4c6ca32d2d16d64606d195b470b51d94498d9281b4a56d2d6451b294c2d536ab10adc446f115bc5c4b211bc856f2270c9bc740add1b2b4749329d116a925b449b59299d8c67645b4526f24a46b11adc5b471792c9bcb41ad ++
      wordBlock 18 51 0xcc8d448b89cad48bd8ad1a50aa09b13270b49d122abc5223648d912833508db4549281d8a6662b190c07649e8b17aad16b4902e276b120354898127614ad854833d2d2cab63312b4c4c931524c68931bc4ca8946349191b4664b2036c83db2236c899b2676d00db40f6d19db46f629180a91a⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : BetaIrreducible0Modes.m3834.check models[3]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix21221.fits)
  all_goals decide +kernel

def input2 : Chunk := ⟨14,
      wordBlock 18 60 0x9887a6d1a2d0b4b5002d6b4bba435204d50035e48e48539b28ea1b3ac6ceb5c4e10139024f5913da2558d9567655bc559035765166ca59d25681b5a101695b8c91a32808ed863c2d8f2b63da2948da528094bda5cd29765262449ad30e646572163b032d100ba642ed8cd67639100e6ce4e2013cad562015d9559a2633008ed8e53009744a6b1b ++
      wordBlock 18 57 0xe81b548da6d4c2e100ba44351c0e8404ca0138a854a016681954025d0298c6265003644cdb943a408e91a4c99937615491152748d20634a9952065af199234e48839324e68939d24ea893ab25571255e495910566495cd25744a32608cd9233a48e9923d648f6b0b6462ec0cd43536910da744daa5382b540d566465b2165b03⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : BetaIrreducible0Modes.m3834.check models[3]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix21221.fits)
  all_goals decide +kernel

def input3 : Chunk := ⟨15,
      wordBlock 18 60 0xb9b3aed4cbb5713c2d4f5913daa558d956765765166ca5a101695b6c0b9b8406e201b9026e991bba4740cdd84076201d9927a101ea897ad32b02ead102b481ad402bda2b40ced076b43dad440b5206d500b734add12b8076e11bb9102e485b94015c857833ab1634e40d3cad562015d9559a2568806e40dbb63743d9e01e7ab26bd64b5216dd95 ++
      wordBlock 18 57 0x2b70256a06b761b991937024e9916b595b4096d1a6d101b5ad6e911db1379102d470b5c496a896e0ade4c9b4656e14bb9d2536664ed8552445ad716c1d5b5316d5c6c999b4a9769d1e48db5bc556f655c49591057449d9107a06de9187a56dea1b7ac6eb4a8ad6b536814daa5382b4ed8d601e599196c8d74655d48576b45daf1⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : BetaIrreducible0Modes.m3834.check models[3]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix21221.fits)
  all_goals decide +kernel

def input4 : Chunk := ⟨17,
      wordBlock 18 60 0x96c0e5b1397216601e9887a6d029b46ab903bb53032460c99833640ce9034a90d6b45244149d054811634859921921464c91952469021a56e32668ca023c2d8f68a528094bda5cd29891262809a86e6a899ad32b02ead102b500b43dad500b744ae01d0e0ac54351887a3b03ac58c342d148d862468cc025d9598c026b1baf592dd95b856ee549 ++
      wordBlock 18 53 0x3a64b6202e880983386ac996912d0d6b634ae08dba102e918bb2346a1b9846e6318b50d6dc85ba56c39aa0ed846b5c96a065af1ac19ab902b644ee902bb112ed1a0d100350014c0054401610064401940068401a20232608ce923a648ee923c648f592b1adad2a2bcadb92203b63160cc66ce8c0ae5035⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : BetaIrreducible0Modes.m3834.check models[3]! input4=true := by
  apply ModeRow.check_shared (columns := Suffix21221.fits)
  all_goals decide +kernel

def input5 : Chunk := ⟨21,
      wordBlock 18 60 0xae40ee246bb532ed5ccdeab39036c0b9b0ad6e201ba646ed85bba476101d88076649e01d7a101e9027aa25eb5cac0bab440ad206b500af192d033b41dad440b5206d500b744add94b9102e500cca033300ccd935033d4a035300d5b47601dd846f6244d8c036689d9b29e0ceac58f5195740d5d0f676349e01eac0aee01ecc0af31adcce935035 ++
      wordBlock 18 46 0x7b32ab761b991b5b946e2a1bc646f2b6d470b59dad712d8c636a89dac6db16374359dcd2b4656e14bb9d2731a5cee9360ce6c199b2666f6a9dd94b444ed6f1b644ee6cad8237648ddad71e81b7a56deb1bad0b6b4a8af0b6bcadcc9835236d49c3563675215dad1⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : BetaIrreducible0Modes.m3834.check models[3]! input5=true := by
  apply ModeRow.check_shared (columns := Suffix21221.fits)
  all_goals decide +kernel

def input6 : Chunk := ⟨22,
      wordBlock 18 60 0xed8c5d9519b3a302b8f40a5b0396c4e66ce9b46b3163cde8b37aace40f3b63d521432460c99833640d2a435ad0e4085244149d054811634859131664862441921464c91952469028c91a32808f2b6524494a025cd2989126a899ab27302ecca033300d40cf5300d89136280d9a276749150d4621e8ec0c52361891a330098c026b1bd5e4b6246 ++
      wordBlock 18 47 0x5d12983383d64cd99b5880d9a076880da56c3c2d9846e6318d664b621e19b2a5a8196b465af19b32b635cd9217648dda46b6b5c0cc0034400d40053001510055001610058801910068808c98233a48e9923ba48f5925270cc9833264d43db5236d49c35276d58db5676⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : BetaIrreducible0Modes.m3834.check models[3]! input6=true := by
  apply ModeRow.check_shared (columns := Suffix21221.fits)
  all_goals decide +kernel

def input7 : Chunk := ⟨24,
      wordBlock 18 60 0x36910da7437654e01e3a911382b4ed8d601e5991b3163cde8b37aace40f3b63d5214b42d2d6b4bba435204d63635b44e50039b28eb1b4e10139024f0b53c644f6895636559d956d155bc558405765166ca5a06d68405a56f30adcca033300ccd935033d4a035300d5bc7611bd856ce6465721751952e990e6ce56201668959b396880d5e4b66ce ++
      wordBlock 18 54 0xd9100ec442daa4bc2d374493364548db34a8cd4033646d852f6500d9524bc64341d932804e2a1528058a016681cd6b7621ed9918b62e2dea8da3336c0cdb1339c093761549d16c1dcdc0b5113d9217691adad70e48839a24ea893ab255992573495d125a4633260d41db5270d4bdb56762d918b6662ec0cd435⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : BetaIrreducible0Modes.m3834.check models[3]! input7=true := by
  apply ModeRow.check_shared (columns := Suffix21221.fits)
  all_goals decide +kernel

def input8 : Chunk := ⟨0,
      wordBlock 18 60 0x24e5093a428c00a7a230c011440490d52460491c1254949585444053532188086b462880920ae4888922a248ca92348901e240b895ad25e48991826c6c9d94276b0a6362a460ab1b2ae90ada5316b4c636470b520354a56d2b594ad852d64500cd427051d254b4b530b614a885b5a1cd288bda2a1b91bca4ac930eb115598a3c8a3a45152618d2 ++
      wordBlock 18 60 0x32649126044d9126668922224c992bc64c8d30e5115618a328a21e336511b61510d54a74860ae26ca29460c792475914833521c1494b848ba12a88ab264a3324074902b2644c991a276549dad28078a036300d4c036440ad102d4807920334899922744ad8d402d500b940358406e101d840ae201b8807a2033900ba40ad912a646ce91bd89310 ++
      wordBlock 18 5 0xcb9445d862cca26c4cc910⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h8 : BetaIrreducible0Modes.m4806.check models[3]! input8=true := by
  apply ModeRow.check_shared (columns := Suffix21212.fits)
  all_goals decide +kernel

def input9 : Chunk := ⟨1,
      wordBlock 18 60 0xa646a991ba899aa274a8bdac6ce490752435491012460495254d4c69a25c79271ea9ca74aab26aaf1ab469195b46d711c2d480752260489c126764a56d2b5951d254c2d646b59dac681d9aba4701d9c1ad72a25cdaaa446e9d12a846ea6f1ab192c0f6b09c2c6f265aa5a7a2a6b46ca74450b54274510b5454952d31ada2709d296d1a9bcaab1b ++
      wordBlock 18 60 0x6498192a864e5193a469221cd92a49829266a4b5a9310b232ac910b244d156165a051b6150911443565205c3acaa40ac244475711d64520ad48335252d98a866e519ba468695aa8972221c992726aa90d6a7192a460a9326c470b332acd12440ad115b48079227448d912b63500b94035676559daa68999a27468e91c48d712a5c5ada644a9913 ++
      wordBlock 18 8 0x70656a0ce6a222cb13449811364460ad2666⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h9 : BetaIrreducible0Modes.m4806.check models[3]! input9=true := by
  apply ModeRow.check_shared (columns := Suffix21212.fits)
  all_goals decide +kernel

theorem span3834 : BetaIrreducible0Modes.m3834.Ranked models[3]! BetaPrefixes.p33 4 12 :=
  ((((ModeRow.Ranked.leaf (j:=4) (ids:=BetaPrefixes.p33) input0 (by decide +kernel) h0).append (ModeRow.Ranked.leaf (j:=5) (ids:=BetaPrefixes.p33) input1 (by decide +kernel) h1)).append ((ModeRow.Ranked.leaf (j:=6) (ids:=BetaPrefixes.p33) input2 (by decide +kernel) h2).append (ModeRow.Ranked.leaf (j:=7) (ids:=BetaPrefixes.p33) input3 (by decide +kernel) h3))).append (((ModeRow.Ranked.leaf (j:=8) (ids:=BetaPrefixes.p33) input4 (by decide +kernel) h4).append (ModeRow.Ranked.leaf (j:=9) (ids:=BetaPrefixes.p33) input5 (by decide +kernel) h5)).append ((ModeRow.Ranked.leaf (j:=10) (ids:=BetaPrefixes.p33) input6 (by decide +kernel) h6).append (ModeRow.Ranked.leaf (j:=11) (ids:=BetaPrefixes.p33) input7 (by decide +kernel) h7))))

theorem span4806 : BetaIrreducible0Modes.m4806.Ranked models[3]! BetaPrefixes.p33 0 2 :=
  ((ModeRow.Ranked.leaf (j:=0) (ids:=BetaPrefixes.p33) input8 (by decide +kernel) h8).append (ModeRow.Ranked.leaf (j:=1) (ids:=BetaPrefixes.p33) input9 (by decide +kernel) h9))


end Seven.GateBits.BetaIrreducible0Rows6
