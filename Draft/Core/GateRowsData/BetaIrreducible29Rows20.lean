module

public import Draft.Core.GateRowsData.Suffix21221
public import Draft.Core.GateRowsData.Suffix32111
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.BetaIrreducible29Modes
public import Draft.Core.GateRowsData.BetaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.BetaIrreducible29Rows20

def input0 : Chunk := ⟨1,
      wordBlock 18 60 0x6a469aa65a52a69d16ab18aada2b16a9181b498d52636499c126764a06d281d4a56d2c604b1912d61518d9467051d254c2d642b591ac646b59992681d9aa646ae91c076702b5c1aa706b5ca89a446e9d12a83c6a0f6a846ec4c94656526334b199467451d314c2e6ae8a9cd1a846aac66b01d1195c470b94633642a19994701c29118a735ac4ca ++
      wordBlock 18 46 0x47459981ca72baccac6607999936686d9b1b6a46dab1ba56b6c4a9b1336ccad4634591a9666469d11b06b2c5ac536a9991866641a9186ae85c0ab72d2e9cd4a83d6a11dab196ada5b01cec4a8b1321267466656c4ce499c9291a4a5692d624b6894dac646a19b59⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : BetaIrreducible29Modes.m898.check models[3]! input0=true := by
  apply ModeRow.check_shared (columns := Suffix21221.fits)
  all_goals decide +kernel

def input1 : Chunk := ⟨3,
      wordBlock 18 60 0xab68ac0a8b36b015ad06358195b0664823a408e9442f210bd844c91152c45ad8686e1ca8872b6223688bda2a1b908ce423690bca4a8892a264aca930b64ca8932b6911ba734aa076a83c6a11bab192c076b132415aa06344195908e8842f1115321a1d872a61cd188bca4a8da83caa11aab19ac07406570199408d8445aa870ba1cd688bc6a070 ++
      wordBlock 18 45 0x22d668ae8423a30646c195e0664c291b116ae4caba40ae942da52b6ccad88e8a2ba20a46042f0113204548868721b5c88bc242f092a2e4b4ba83d6a11dab696c0730665423631133a2233a744ea074056a61a198ae96423490bd24a8c92b324caca52a69d16⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : BetaIrreducible29Modes.m898.check models[3]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix21221.fits)
  all_goals decide +kernel

def input2 : Chunk := ⟨7,
      wordBlock 18 60 0xc5b5b1716c8d8199956a99ac4cec8d8d995c6a469aa1d6a995ca8c72d3294a9a70ba9d16ab18aada2b16ab16d1c5c4722f1c9bcb4274d18cf468b642b59992681d9aa606a991c076706a9ca8872a26911ba7442a0f1a83daa11bab192c076b132710adc456f1712c846f2364d02b74688d1a25aba2a7347474c66651a070701c29118b132b2361 ++
      wordBlock 18 41 0x1a95aa56a742f46607999936686da9596a56e95aca56b6c42bb1336c5adb30aecc2dc88d72366c98d72636d0bcb42f6646a599916a57295aaa7446c1acb16b3215ac8bcb2362d0bc5aba172a2dcb4ba7352ac65ab696c4c8c42bb115e⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : BetaIrreducible29Modes.m898.check models[3]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix21221.fits)
  all_goals decide +kernel

def input3 : Chunk := ⟨8,
      wordBlock 18 60 0x92b324c2cc856326f2d09d34633d1a2c15ad06358195b0664823a408e9442f611524454b116b61a1b872a21cad8734a22368a86e423692a224a8992b264aca930b7111bc456f115cc5c431712c846f2159c8d9340add1a274749056a818d10656423a210bc445ac868761ca9873464a8d930bb211ad1d3019941132a1c2e8735a22f1c42a3474b ++
      wordBlock 18 32 0x8ae8414ad0664c291b116af2235c8d9b2635c98db2676d09d829180a56044c8872b242f0c447b115ed1d28199508d8c44cec8573468d056a4291a0a56a1a198ae962da2909d24a8c⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : BetaIrreducible29Modes.m898.check models[3]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix21221.fits)
  all_goals decide +kernel

def input4 : Chunk := ⟨10,
      wordBlock 18 60 0xc9bcb4070d09d3468b250b895ad25c40971225e509a1b26c609b1b298d4a6362ac60ab1b2ae90c42b310b4c5ad318d9181b4656d2636499c129594a56d2c644b5854670530ad4c2dc42b7111bc456f115cc846f2159c856f2364d02b74688d1a2495aa25c4c9a1d298ccc5ac4b199467451d314c2ec42a4aa1d2ae94c5aa4657310a8c846340a8 ++
      wordBlock 18 38 0x32b34c4ce466551d1626c792675d09db42f6498c54daac42bb111ec457b16d6c847722702a87b111ac857095a925b449a1926c64c42a31328cb4c45b45181c4665126f24a469295a4b1892d624b6894dacc5c4722f1⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : BetaIrreducible29Modes.m898.check models[3]! input4=true := by
  apply ModeRow.check_shared (columns := Suffix21221.fits)
  all_goals decide +kernel

def input5 : Chunk := ⟨14,
      wordBlock 18 60 0x39b393843566515d9559b39674e8cd863b6398a18b42e2d400b5ad2ee90d500358d8d79235e50e5003ac6d38404f0b53d64559d9584059d25681b5a075695b8ca023cad94a0252f69734a628098a166a1b9aa266ac92d0acb50335408d7953a87938444f58d56355a11a3c2b948d652859a878b5aa358ccea1d4f0b956335a5723c2e94bc66a1d ++
      wordBlock 18 33 0xe4885644262402d0a4bba135404d63135e44e48d3941538424e4093daa5644d674a5a06968425a56a32668ed86523497652624498a126a8c9ab30b5ac3ac6156705a5663ca835414e4ca⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : BetaIrreducible29Modes.m898.check models[3]! input5=true := by
  apply ModeRow.check_shared (columns := Suffix21221.fits)
  all_goals decide +kernel

def input6 : Chunk := ⟨15,
      wordBlock 18 60 0xb5216dd95b807938404f0b53d614f5915636559d1567656101674959d31681b6c2a5b0ad6c6a9b8406e205ba646ee89bba4741d1d07676101d88076205d9927a201e8857aa26b440ad11ab500b41dad444b7346dcd2b744add13b846ee440b9112e4c94e1113c2b558d5674b6c2a1bba5741c1d88576655e846ad40ee118b933956335a111d994 ++
      wordBlock 18 29 0x15d925a5613c624f6a956315765166ca59d29bb61741cde8427ad72dd94b9116e5054f181ba6055c4d5d9559b39674e6e98dbb636ee8dd0757807ab02bad6aad0f5⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : BetaIrreducible29Modes.m898.check models[3]! input6=true := by
  apply ModeRow.check_shared (columns := Suffix21221.fits)
  all_goals decide +kernel

def input7 : Chunk := ⟨17,
      wordBlock 18 60 0x1611062461a1123cae9891ab02bad10ad035b5116dcd5b807ae11e0cd9033a20ce9035ad14bd858d116348599219524695b8ca023c2d8f2a63cad948ce5280973465cd298a026a899ab2ab440ad11ad076b43c6d444b5402d503b734add12b846ee440b932433631665464ce8f0ae52859a87a6aceb41c2e1180d6a864ca8ca0652819a876e4ca ++
      wordBlock 18 28 0xaf2b86918af2a6bcad0ce8e3d63af18c33660e40854811664c691a8f6aa5cd49ab32bc62af6aadcd4b8476e4cd0d6b069598f2a2b444af18033a10e40c5485⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : BetaIrreducible29Modes.m898.check models[3]! input7=true := by
  apply ModeRow.check_shared (columns := Suffix21221.fits)
  all_goals decide +kernel

def input8 : Chunk := ⟨21,
      wordBlock 18 60 0xd9b3b674e6c2b5b1aa6e101b8466e205ba646ee89bba4741d9d88076205d9927a101ea89ad402bc64b43c6d0f6b5102dcd1b734add13b846ae11bb9112e4c9cc2b73300ccc0b3364d4c035712d846f615cd8a036285d9a276749d9d31bba5741c1d88576655e846ad40ed070b540ae118b911ae4cecc2a33303ccd8f61187a111ea8daf19b5281 ++
      wordBlock 18 11 0x1bb636ee8de01eac0aeb5aab7356dd95cc0af5035d4bc75633⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h8 : BetaIrreducible29Modes.m898.check models[3]! input8=true := by
  apply ModeRow.check_shared (columns := Suffix21221.fits)
  all_goals decide +kernel

def input9 : Chunk := ⟨22,
      wordBlock 18 60 0x8ed8e3c668f2ba5cd597657302bcc2af5035d58cf601ed847b668ed9d3833640ce9035ad14bd858d11634859921932465491953232808f2a63cad948ce523694a025cd19734a628098a166a1b9ab266acacc2a730adccc033302ccd935300d5c4b611ad846f674c166563c2b94a165cd698a066a1e9ab3b30a8ccd8c33610d6a864ca9a8775713 ++
      wordBlock 18 24 0x195223dac94bc038440d6a459138f6aa5cd4976526a8cccc1b3366d5c4762840d6b0654bd5c4366880d4083903152145844189186844⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h9 : BetaIrreducible29Modes.m898.check models[3]! input9=true := by
  apply ModeRow.check_shared (columns := Suffix21221.fits)
  all_goals decide +kernel

def input10 : Chunk := ⟨24,
      wordBlock 18 60 0xd9b38b42d2d0b8b5002ee88bba435400d63635e48d7943a86ceb1b4e1013c2d4f1913d614f591584059d25674c5a101695bcc2a730adccc033302ccd935280d4c0f5712d856f615cd8a036302d9a27668dd9d30b42b2d40cbba535408d6353a87938444f0ad3d63558d5681e5a11b30a8ccc0f5285d8460b502358ccea1d558cd58445a1133361 ++
      wordBlock 18 18 0xd4c18d6f1394153d62d9d28eb1856118d48539328ea8d566515d9559d3b5035d4bc75301d857b6306⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h10 : BetaIrreducible29Modes.m898.check models[3]! input10=true := by
  apply ModeRow.check_shared (columns := Suffix21221.fits)
  all_goals decide +kernel

def input11 : Chunk := ⟨0,
      wordBlock 18 50 0x258b896d629475162e475912c1d4b69548735252d4daa84aba12d68b0764a3392d2cc43231408c79331ead182c461111d5e4759a221988a062acd250b0942e26878c42b4607926354a065281d888d6423226870c632470b146322ac74aba5316a9181c46571463351d2e1c2e8735a22f1⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h11 : BetaIrreducible29Modes.m1006.check models[3]! input11=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input12 : Chunk := ⟨1,
      wordBlock 18 54 0x92bc8a5a531c49162e458d919104a4614840521c9495b848ba123484a1212d684bda226088a0223a08b2b62da590aa24a3331328c502318ad182c466511d668a9962a8d250b0942e25e40979426c78ab182ae8126754b1814c2b8687a1ca890bca4ac8930ae4ca825c589a1c316a11c2c519c8aba551d2e1cd6⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h12 : BetaIrreducible29Modes.m1006.check models[3]! input12=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input13 : Chunk := ⟨3,
      wordBlock 18 56 0x5244897ac29e84c792458d9184046441191849d254872525294d4a848da128684aba12f6876b22c1d9334a4daa2a8d4c4ca314091994471991d168707a23618ab362af5250b895ac25c40979426c78ab18460792635499c128194a07529594b58546708687a4ac892b28a6312ae8546728735222f090bc0c5aa870ba2a1d⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h13 : BetaIrreducible29Modes.m1006.check models[3]! input13=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input14 : Chunk := ⟨7,
      wordBlock 18 58 0x3122cc7a8464594d48889964af226e90a5a5296b4c48831bc8c71232c6ccb4b45b591910476b12749521c9494b5256e128084ab212d684bda22608ad662b618b2b62da593348c4ca31a2cc713466511c664745a23618a9962a8d256b0971026c78ab18499d529594b1812d604b585467051d221cd090bca4a8892b2129582ae961cd6⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h14 : BetaIrreducible29Modes.m1006.check models[3]! input14=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input15 : Chunk := ⟨8,
      wordBlock 18 49 0x24af249d2546f252522122e84a0212ae84b5a12f686d7223608b0764cd22a8d4c4ca31528c68b31c4d19948886623618ab34942e256b0971025e509a1e298d4ab184607928194a0752d604b5861a1e872a2223592b2a4cab2ae851958498c61cd492a2cc5aa470b9474b88bc62a1d⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h15 : BetaIrreducible29Modes.m1006.check models[3]! input15=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input16 : Chunk := ⟨10,
      wordBlock 18 54 0x869921b64258b9162e459d9191049d2527615210d48735252e122e84a0223608ad862c1d8b6964a33310c8c50231e4cc7ab461111d5e4759a228188d84942c25c409a1e26c60a6354607926354a07529594b5814748530ae1ca8888d6423292a224cab2ac651958870b0aba5316a9181c470b9463351d2e2a1d⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h16 : BetaIrreducible29Modes.m1006.check models[3]! input16=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input17 : Chunk := ⟨14,
      wordBlock 18 56 0x45d9aa0cd6a065c032a511a94aeb140d162e45b592da5518a9915e668719a64680d5a1a56a865aa897210dc87372649c993726a9ca7372d2e90d6a7192a4c9a9416ad1dab696c1abb3449182c461111d6666111aa1da719ac502b16a92635706aaa0f1498c54632530a990ae706aea11db01cd181c470b9463351d2daba5⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h17 : BetaIrreducible29Modes.m1006.check models[3]! input17=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input18 : Chunk := ⟨15,
      wordBlock 18 51 0x14da864579a8406a201c990a72b29d94a76b2a475a93c2a518b1222ccd2b3449182c47599981c6a9d5aa8da719a9d1eb06a2c442b11cac502499c12675530adaba072a22c0f2470b12c65519c99990701ce911ea81d6ac65b01cec4c8460711c2e518cd474b66651aba5706a2a070a8462c4ca⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h18 : BetaIrreducible29Modes.m1006.check models[3]! input18=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input19 : Chunk := ⟨16,
      wordBlock 18 55 0x126c949982cd13458b916d6476512c1d5252d901e66e51a1a56a865aa896ac65ab617022dc87072641cb4ba56a29c64a76b2a465a9336a4f5a9406a519b1102c488461119884666b1aa1d6a9d5aa8da72bac1a8499c126754a065281d519c191aca7442a119498c52c6566641ca8ba81d51c2e51d2dc070a4462a118⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h19 : BetaIrreducible29Modes.m1006.check models[3]! input19=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input20 : Chunk := ⟨17,
      wordBlock 18 56 0x66c619b1ea547917164759146ca536a99b5c6a101aa196ad65c842721c1c8727264a9500a76b2a470a9336a500b1402cd12b36a918d44719999ac68181aa1d6aa369110a72bac442b11cac5024607926354a065281d4b1812d61519c191ac701c9c1aa51d2990ae6ae86a0f5b13211c2e681c29cd6a745aa118b01c2c4ca⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h20 : BetaIrreducible29Modes.m1006.check models[3]! input20=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input21 : Chunk := ⟨18,
      wordBlock 18 53 0x116d645c59494b66201a8806aa25ab196ad65c842721c9c8837264dc9ab72d2e90d6a5402a4f0a9406a505a9466c033b1402cd12471991d1664561aa1da4442a060b11cac5aa498d526704a07529594b5812d6151d214c2b706a9ca88ab1811958518c94c2a72a2e911ea8476c4c8642a1aba5701c29d16⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h21 : BetaIrreducible29Modes.m1006.check models[3]! input21=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input22 : Chunk := ⟨19,
      wordBlock 18 58 0xa92251710458b926f149d25901e645799880668719a6466e91a8806aa25ab196ad65c8737220dc992729cdcb4ba407a94a8a7192a501a9462a519b00aec488b1402cccab36a918d4518ad984468561c088a719ac5aa4607929594b5812d61530adc1aa72a22a0f14a561474a6ae85ca8ba7352c073470b94633642a19994a8462c4ca⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h22 : BetaIrreducible29Modes.m1006.check models[3]! input22=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input23 : Chunk := ⟨20,
      wordBlock 18 54 0x72e4d471345b51cb4a476b14d4a661019b5c66e519ba46a201ab59700cdc993a56a29c64a72b2a460a91d6a4c9a9416c033b1222ccd24611118d46621198ac666b1aa1d6a9d5aa8d6ac7691a8a8182c42ab14092670499d5281d4b1812d61519c14c2b646b1ca88ab182c0f251d299990706aea11d701c2c4ca⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h23 : BetaIrreducible29Modes.m1006.check models[3]! input23=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input24 : Chunk := ⟨21,
      wordBlock 18 59 0x1a15945c5946ca521099076686b5aa896ac65ab59721c9c88372641cb4ba43da9c64a76b2a465a91d6a4f0a9406a519b12a2c5a8b34491844471991d16646419884666b1aa756aa369d1eb06a2c442b11cac4f2499c126754b5812d61519c190ac6ae81c07272a229d10a8466ac60b01c9467266641ca8ba4479474ba4462a070a8462c4ca⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h24 : BetaIrreducible29Modes.m1006.check models[3]! input24=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

theorem span898 : BetaIrreducible29Modes.m898.Ranked models[3]! BetaPrefixes.p33 1 12 :=
  ((((ModeRow.Ranked.leaf (j:=1) (ids:=BetaPrefixes.p33) input0 (by decide +kernel) h0).append (ModeRow.Ranked.leaf (j:=2) (ids:=BetaPrefixes.p33) input1 (by decide +kernel) h1)).append ((ModeRow.Ranked.leaf (j:=3) (ids:=BetaPrefixes.p33) input2 (by decide +kernel) h2).append ((ModeRow.Ranked.leaf (j:=4) (ids:=BetaPrefixes.p33) input3 (by decide +kernel) h3).append (ModeRow.Ranked.leaf (j:=5) (ids:=BetaPrefixes.p33) input4 (by decide +kernel) h4)))).append (((ModeRow.Ranked.leaf (j:=6) (ids:=BetaPrefixes.p33) input5 (by decide +kernel) h5).append ((ModeRow.Ranked.leaf (j:=7) (ids:=BetaPrefixes.p33) input6 (by decide +kernel) h6).append (ModeRow.Ranked.leaf (j:=8) (ids:=BetaPrefixes.p33) input7 (by decide +kernel) h7))).append ((ModeRow.Ranked.leaf (j:=9) (ids:=BetaPrefixes.p33) input8 (by decide +kernel) h8).append ((ModeRow.Ranked.leaf (j:=10) (ids:=BetaPrefixes.p33) input9 (by decide +kernel) h9).append (ModeRow.Ranked.leaf (j:=11) (ids:=BetaPrefixes.p33) input10 (by decide +kernel) h10)))))

theorem span1006 : BetaIrreducible29Modes.m1006.Ranked models[3]! BetaPrefixes.p331 0 14 :=
  ((((ModeRow.Ranked.leaf (j:=0) (ids:=BetaPrefixes.p331) input11 (by decide +kernel) h11).append ((ModeRow.Ranked.leaf (j:=1) (ids:=BetaPrefixes.p331) input12 (by decide +kernel) h12).append (ModeRow.Ranked.leaf (j:=2) (ids:=BetaPrefixes.p331) input13 (by decide +kernel) h13))).append (((ModeRow.Ranked.leaf (j:=3) (ids:=BetaPrefixes.p331) input14 (by decide +kernel) h14).append (ModeRow.Ranked.leaf (j:=4) (ids:=BetaPrefixes.p331) input15 (by decide +kernel) h15)).append ((ModeRow.Ranked.leaf (j:=5) (ids:=BetaPrefixes.p331) input16 (by decide +kernel) h16).append (ModeRow.Ranked.leaf (j:=6) (ids:=BetaPrefixes.p331) input17 (by decide +kernel) h17)))).append (((ModeRow.Ranked.leaf (j:=7) (ids:=BetaPrefixes.p331) input18 (by decide +kernel) h18).append ((ModeRow.Ranked.leaf (j:=8) (ids:=BetaPrefixes.p331) input19 (by decide +kernel) h19).append (ModeRow.Ranked.leaf (j:=9) (ids:=BetaPrefixes.p331) input20 (by decide +kernel) h20))).append (((ModeRow.Ranked.leaf (j:=10) (ids:=BetaPrefixes.p331) input21 (by decide +kernel) h21).append (ModeRow.Ranked.leaf (j:=11) (ids:=BetaPrefixes.p331) input22 (by decide +kernel) h22)).append ((ModeRow.Ranked.leaf (j:=12) (ids:=BetaPrefixes.p331) input23 (by decide +kernel) h23).append (ModeRow.Ranked.leaf (j:=13) (ids:=BetaPrefixes.p331) input24 (by decide +kernel) h24)))))


end Seven.GateBits.BetaIrreducible29Rows20
