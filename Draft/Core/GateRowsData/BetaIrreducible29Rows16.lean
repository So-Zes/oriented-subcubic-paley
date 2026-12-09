module

public import Draft.Core.GateRowsData.Suffix32111
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.BetaIrreducible29Modes
public import Draft.Core.GateRowsData.BetaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.BetaIrreducible29Rows16

def input0 : Chunk := ⟨114,
      wordBlock 18 59 0x21ba09287413a0052a023a40952029180a56c45ad8b696423690bdb102ec4d83201dc98c72749d09c3468e10bc62acd8ae964231930bb1713d01c015ac0635822f508e9429591152e1a1e872a24a88932a24cabc42b31710d1a234748056a019580664023a0115221cac92a2f10aec8d8340ab08bc42361870ba1cd6c45632118d1a2f474b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : BetaIrreducible29Modes.m1060.check models[3]! input0=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input1 : Chunk := ⟨115,
      wordBlock 18 60 0x9334018d208e9024cd095242918116a448d0872b61cd2888da226092a264daac5c4b201dc847b2631c9bc740add09c34689d1d2415aa0a57042f1868762acd908c64a8d92b364c2e932bb2070c83c34070056b018d608bd442f28687a1cd092b23115cc5c4018d0113221cd488bc22a19c42bb1716d1d28195c08bc444ca870ba2a1dc44632118 ++
      wordBlock 18 1 0x22c60⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : BetaIrreducible29Modes.m1060.check models[3]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input2 : Chunk := ⟨116,
      wordBlock 18 59 0x291d872af2305c98d41360056b4195b0952025ad0a46045491264e12f68686e1c2a8aa262da590bda4a1b92a271360c5c4b215bd00cf46f2d1c4b4749056aa1a1d8ae971713c8c074070d18cc18d608e9429591152c45ab888d64232908ce4c2bc5c4347480634022f008d8044c892a2f111ec847723601132a1cd68a87710a8c8463468b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : BetaIrreducible29Modes.m1060.check models[3]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input3 : Chunk := ⟨117,
      wordBlock 18 60 0xc9d322c64872af215c0644022f408e902548095242918113261a1b8734a2a1b8a8722ba192a264ac9c456f1360c4d9b211bc8c032689d01cf4689056a8295c90bc64c2ec5c4f4673056b0195e0a564454b8687a423390bca4a8892b2a4c2b932a24cabc5c432119d1d201958115224a8bc457b2360d1d28199408bc444ca870bb10a8c846340a8⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : BetaIrreducible29Modes.m1060.check models[3]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input4 : Chunk := ⟨118,
      wordBlock 18 60 0xa477268804e8014a80634819930952425ad1152449901264e1c2a8734a23a08ae862c65909c24ac9c446f1280c5c4b2035c8d9326f1c9d27402bd02b74270d18cb46f2d1c4b4749056a8295c10bc61a1d8aa3642f192a371713c81c34633056b023a510bc845ab872a2423392a224aca932a346880664023a0116a21cac8735018d48a87710a8 ++
      wordBlock 18 5 0x21ba286e821ba48b69316d2⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : BetaIrreducible29Modes.m1060.check models[3]! input4=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input5 : Chunk := ⟨119,
      wordBlock 18 57 0x12661244f1266932a7268d04e8018d20952025ad0a46042f6116b4495b1264212f6872b62cad8b6964a89932b7115bc5c4b2075c847b215bd056f47498a9962a8dc8c0740700635823a50a564454b8734242f2932a24cabc5c432119056a018d008e8042f0115221cac90bc32360d02ac199408d861cd6c42a32118d1a2f474b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : BetaIrreducible29Modes.m1060.check models[3]! input5=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input6 : Chunk := ⟨120,
      wordBlock 18 52 0x1244c19100933429180a56c42f6872b61cd288bd24ac9c40bb1360c8077215bc8d932749056a8295c10bc61a1d908c64c2ec5c4c15ac0635822f50a5661a1e872a242f292a224aca932af115cc5c434688d1d20195808d8045488735310aed1d28195c08e8444ca870ba2a1dc45632118d1a2f474b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : BetaIrreducible29Modes.m1060.check models[3]! input6=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input7 : Chunk := ⟨121,
      wordBlock 18 59 0x1266c4998291d0634823a409320291810bd8499386d721c2a876521dac889822ba1930b716d6c5c4b211bc89832364c9bc72749d09c346f2d1d2415aa0a57042f1868762ba590bc72070c83c34070d03c34713056b023a50a56445ab87342423292b224aca930af115cc5c4018d008bc044c88735242f0c447b1716c84761cd6c84632361⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : BetaIrreducible29Modes.m1060.check models[3]! input7=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input8 : Chunk := ⟨122,
      wordBlock 18 58 0x12440291d056b419100664825ad0a46045491264e1c2a8a86e2a1c92a27102ec456f1366c5c4b2035c856f215ec8d932749d01cf4689d1c4b4749d1d3815aa0a5721a1d8ae972301d19cc23a50a56445ab8687a1ca8908ca423392a224ca8932af1710d1a23474806560236086873211d065702361116aa1c2ec42a32118d1a2f474b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h8 : BetaIrreducible29Modes.m1060.check models[3]! input8=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input9 : Chunk := ⟨123,
      wordBlock 18 55 0x213a0c9a23268d096b44549126421cd288e822a1b8a8722da5c456f1366c81d720adc856f215ec89832364c8d9b4033d09c34749056a8295c10bc62a6590bc64a8d930bb2070d18cf4673056b023a50a564454b8687a1ca8908ce42f292a224c2bd1a2015a80664023a0872b3115e0665022f11132a1c2e88bc710a8⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h9 : BetaIrreducible29Modes.m1060.check models[3]! input9=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input10 : Chunk := ⟨124,
      wordBlock 18 59 0x22c648b693268808e9024cd1264049938686e1c2a88e822a1b8b1962da592a264ac9c40bb1284c5b5b1712c83d72260c98c72689c9bc7402bd00cf4632d1a27468ed1c4815aa8ab362ba5908c64a8d932bb1713d01c34633056b022f58687a1ca8908ca423392a224ca8d1a2015a808e8045a8872b3211d0665022f1116aa1c2e8735b10a8⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h10 : BetaIrreducible29Modes.m1060.check models[3]! input10=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input11 : Chunk := ⟨125,
      wordBlock 18 59 0x1260c498018d2093342918872b61cd2889822a1b8a8724ac9c42b71712c80772035c856f2260c8d932689d00af40add19cb46f20a57042f1868762acd908c64caec81c320f0d01c340f0d18cc18d608bd442f21152e1a1e873422235908ce42f292b2a4c2bc457317100634022f010bc044c8870b242f0c5c5822f1870ba1cd68a8772118⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h11 : BetaIrreducible29Modes.m1060.check models[3]! input11=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input12 : Chunk := ⟨140,
      wordBlock 18 60 0xd08c49a1a26c6b268d25e48aa1c2ae8cc429316b4c79232d2d1c2a499d92c2d4b1912da551d394843c456f1286c4d9b16d6c80d720f5c8d932366d00cf4073d02b740aed1a27468e250a895aa25e4c9a1d26c751cd647599281c4a5712c66530bb1713c8bc4942c250b89a1e298d4c42b4a077115c298c51c2cc42bb211d2a874c633460714673 ++
      wordBlock 18 10 0x523454cd129334c48931324ca8932b2519925264ccacd⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h12 : BetaIrreducible29Modes.m1060.check models[3]! input12=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input13 : Chunk := ⟨141,
      wordBlock 18 54 0x53641491052640cac8536a3268d25c48c48831320cb4b46641295b4b5914843c4d9b2075c856f2260c8d932366d01cf40add09c0a633313291d664a0712d66530bb4070d03c0942c250b89794268789b182ac6126754b1814670c457095a8316a11c2c519cb17162ae94c633465711c2e519cf10a8c44632118⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h13 : BetaIrreducible29Modes.m1060.check models[3]! input13=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input14 : Chunk := ⟨142,
      wordBlock 18 59 0xcac9526434231d0bc49ba0c9a3496d631220c54832a2ccb4b46441195b466412c645256d4c2dc40bb1284c4a1b1360c5b5b201dc89832270d02b740aed09c3468e461111cd6530bb2301250b895ac25e409a1e26c60a6352ae812635499c1281d4b5812d61519c321192ac64c5a84656129584b19710ae2ae95474bc42a32118c8d87468b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h14 : BetaIrreducible29Modes.m1060.check models[3]! input14=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input15 : Chunk := ⟨143,
      wordBlock 18 60 0xd08c4cac847183268dd02a4aba431400c5a94644126764b591467651d254840536ab102ec4c0316d6c5c4b2035c847b2260c8c032364d02b74270256a89a1d31328c54a466511c664a5732070c8a074070d03c0942e256b09710268789b1826c78ab184607926704a065281d4b1812d61519c3115c298c54672c42bb474a2a874c5aac44632118 ++
      wordBlock 18 8 0x536454d1031224c4c932a24cac9523414910⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h15 : BetaIrreducible29Modes.m1060.check models[3]! input15=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input16 : Chunk := ⟨144,
      wordBlock 18 56 0x32a2549105264d2748252a09792296b4c4c832a2ccb4b46441195b4a1012c2d4b695467651d254c2d536ab1300c4d831712c80d72260c89c342f0250a8979326c74c4ca471991cd6c5c4f2301d01c340f026c78ab18316ad2635499c1281d4a564c632c447b211dc8d8340ab2a874aba5310a8c633518cf10a8c84632158⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h16 : BetaIrreducible29Modes.m1060.check models[3]! input16=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input17 : Chunk := ⟨145,
      wordBlock 18 60 0xc49992748c85732688252a097922ae90c48832d2d19104b1912d6451d25474e536ab115bc4c031360c4d9b2364d01cf474e256a8c4ca47599281c4a5712c664b5994c2ec5c4f22f1250b0942e25c409794268789b182ac60c42b4a5672119c856746882ac64aba1465611c2c4a563115ec8d83474a318cd181c470b9463351d2f10a8c846340a8 ++
      wordBlock 18 5 0x1499132a24cac9476a94910⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h17 : BetaIrreducible29Modes.m1060.check models[3]! input17=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input18 : Chunk := ⟨146,
      wordBlock 18 60 0xc498342f1268689ba032a21467525e489ba42ae90c488316b5181a4606d1990470a92c6451d254c2d536ab111bc4a031284c4d931712c80d72075c846f2260c8d934270d0a0346f2250a895aa26c74c54a31e4d19944a5731713256b097902ae80c42b499c126754a07529594b1812d61519c310ac2ae84c5a84b197211d2a874c633c42a340a8 ++
      wordBlock 18 5 0xcac932d251992526414993⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h18 : BetaIrreducible29Modes.m1060.check models[3]! input18=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input19 : Chunk := ⟨147,
      wordBlock 18 60 0x292354910526431266c8997268d25c48a5ad31320c5ad32a2ccb4b459d919104656d1990476b12c64519d9474952109495bc4a1316d6c81d7211ec89832270d02b7415bd0bc346f231328c502466511c66473591d16c5c4f2301d01c340f026c60ab182ae8126704a56710acc84672159256a119584a5612c65519c8aba551d2f10a8c8463468b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h19 : BetaIrreducible29Modes.m1060.check models[3]! input19=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input20 : Chunk := ⟨148,
      wordBlock 18 56 0x52644ca8932b251daad08c7268d252a096d6298d8aba431220c548318d919104656d2d6451d254daac40bb1300c4d8320f5c8c032364d0c03468e256a89a1d31328c54a466511cd6c8bc72301256b09a1e26c60a6352ac6126354a07529594b5834688298c4ab194656310aed02acaa1d316a91c2e51d2f10a8c8463468b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h20 : BetaIrreducible29Modes.m1060.check models[3]! input20=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input21 : Chunk := ⟨149,
      wordBlock 18 60 0x5244149135264f1260c499b42f132b211c60c857097922ae90c4c8463411910470a9467651d254c2d536ab1300c5b5b2260d09c34749250a8979331328c54a31e4d18d4471991cd64745926334a5712c66c5c4f2070c8bc74070d03c095ac25c409b1826c78ab18310ad26704a5652c60c45732159519cb111ec8477474a2a874ab1d318cf2118 ++
      wordBlock 18 2 0xc9b20cac9⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h21 : BetaIrreducible29Modes.m1060.check models[3]! input21=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input22 : Chunk := ⟨150,
      wordBlock 18 55 0xca89524414993252a0979231220c4a832a2d2c2d51d254daac4a031366c5c4b4073d1a24942a26c74a6334759926734a071295c530bb1713c8c04942c250b89710268789b182ac60c5ab46079195e4a5652d604b5872159d1a20c632470b12958518cb211dc8d8340ab2ae94c42a460711c2e518cd474bc42a32118⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h22 : BetaIrreducible29Modes.m1060.check models[3]! input22=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input23 : Chunk := ⟨151,
      wordBlock 18 58 0x29234cac932d251992476a94990c499b16d2d0bc4ca88c9a23268d25e48c488466412d6451d271280c4d9b2260c8a032364d00af4073d09c095aa31328c54a4759926734a071295c4b59b2070250b0942e25e50c42b465792670499d529594b1814670530af10ac256a09a1c316a12c6551d2b115e2ae94c633518cd474bc42a340a8⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h23 : BetaIrreducible29Modes.m1060.check models[3]! input23=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input24 : Chunk := ⟨152,
      wordBlock 18 59 0xa48829334cac95264f4231d0bc4ca88c9a20979226c6ca5052ae90c488466412c64521014daac40bb1280c4a131712c83d72260d00af4689d1a38942a256a89b1d31e4d1994498cf2070c8a074070250b895ac25e40979426878aba0310ad181e499c126754a065281d4b1814670c42b0aa19316a14632c42bb211d2a874c5aa318cd1c2e⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h24 : BetaIrreducible29Modes.m1060.check models[3]! input24=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input25 : Chunk := ⟨153,
      wordBlock 18 60 0xc5b4b4231d0bc51c60c9a34971231320c63132d2d19104b191474e521014843c5b5b1712c83d7215bc8d934033d01cf40add0c034689d1b289a1d313291d664a071295c4b19b20f0c8a074070d03c0942c250b89710268789b1826c78a6352ac60c42b465792635499c128194b1814670c5c409716268714672c42b8aa1d318cd181c518cf2118 ++
      wordBlock 18 2 0x32b271260⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h25 : BetaIrreducible29Modes.m1060.check models[3]! input25=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input26 : Chunk := ⟨196,
      wordBlock 18 60 0x4f6966b4b39e4d5d668eb34b50536c6cdba339e4936364dd393c2d5759168435b0b23da2948da5286968726a199a86e6ac99b0b66cd52ee94e5aa3ab35579356571674b8cbc63d6697358d503358d13846948ce5cd198a166a1a2d0a4e5053a8713c2a558c558435a06a3286948d0b42a2d408b5aa35e4ce5024f59958445a07168448ca066acd ++
      wordBlock 18 1 0xd6d6⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h26 : BetaIrreducible29Modes.m1060.check models[3]! input26=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input27 : Chunk := ⟨197,
      wordBlock 18 60 0x2d6b4b63635400d7163686cda1c36e90e48d396b4ea1b3ad3136764e4095636559c95d6459b2968405a4096c2c5b18a32668ca023cac8f34a528094bc25a1b96a325cd29765262449b2b66cd22ee94e4ca3ae95595c59d2e3d6697358b42e4e119674c5a116523398a166aca4f18a523494a1262849aa30b502358cce5024f59958445a0716844 ++
      wordBlock 18 11 0x26c2b8c9823da59ad2d5d668e99538455611a32858cbca6245⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h27 : BetaIrreducible29Modes.m1060.check models[3]! input27=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input28 : Chunk := ⟨199,
      wordBlock 18 60 0x4e41958468ca1662422d8d8d50035c58dba439234e7923ad3136314d9d93c2d5759166ca5a10169025b0b56d648c99a3ac98f0b63da294a1a52f0968665a89976526c2d9b34a6cd439528e5aa3ab3558d45657232f18cd865cd62d0b8bba235e513d619734662852d6a4bba1358c4d7914f18968428ca1a5cd42d408ea1d4f0b9695c8ca066acd ++
      wordBlock 18 9 0xd4864d8d632f536d7156d68c982524696d715d16⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h28 : BetaIrreducible29Modes.m1060.check models[3]! input28=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input29 : Chunk := ⟨203,
      wordBlock 18 60 0x35400d71636c6cdba439400e5ad3ac6536764dd2538404e4093c65559d957495644d595b59d2569025a46969585b19632668cbda3b618f34a5244949d2528094bc25a8996a2e5cd297652624498a026a899aa2e6cad2ee94eba556651674b8cd863cd697358b5063540cd7944e1193d615a116528398a166aca35404d7114f18a6a8c2d4096844 ++
      wordBlock 18 13 0xe68b5745a3a653520ce5ac4e40539065a56652f29890a62452d6a0b716⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h29 : BetaIrreducible29Modes.m1060.check models[3]! input29=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

theorem span1060 : BetaIrreducible29Modes.m1060.Ranked models[3]! BetaPrefixes.p331 42 72 :=
  (((((ModeRow.Ranked.leaf (j:=42) (ids:=BetaPrefixes.p331) input0 (by decide +kernel) h0).append ((ModeRow.Ranked.leaf (j:=43) (ids:=BetaPrefixes.p331) input1 (by decide +kernel) h1).append (ModeRow.Ranked.leaf (j:=44) (ids:=BetaPrefixes.p331) input2 (by decide +kernel) h2))).append (((ModeRow.Ranked.leaf (j:=45) (ids:=BetaPrefixes.p331) input3 (by decide +kernel) h3).append (ModeRow.Ranked.leaf (j:=46) (ids:=BetaPrefixes.p331) input4 (by decide +kernel) h4)).append ((ModeRow.Ranked.leaf (j:=47) (ids:=BetaPrefixes.p331) input5 (by decide +kernel) h5).append (ModeRow.Ranked.leaf (j:=48) (ids:=BetaPrefixes.p331) input6 (by decide +kernel) h6)))).append ((((ModeRow.Ranked.leaf (j:=49) (ids:=BetaPrefixes.p331) input7 (by decide +kernel) h7).append (ModeRow.Ranked.leaf (j:=50) (ids:=BetaPrefixes.p331) input8 (by decide +kernel) h8)).append ((ModeRow.Ranked.leaf (j:=51) (ids:=BetaPrefixes.p331) input9 (by decide +kernel) h9).append (ModeRow.Ranked.leaf (j:=52) (ids:=BetaPrefixes.p331) input10 (by decide +kernel) h10))).append (((ModeRow.Ranked.leaf (j:=53) (ids:=BetaPrefixes.p331) input11 (by decide +kernel) h11).append (ModeRow.Ranked.leaf (j:=54) (ids:=BetaPrefixes.p331) input12 (by decide +kernel) h12)).append ((ModeRow.Ranked.leaf (j:=55) (ids:=BetaPrefixes.p331) input13 (by decide +kernel) h13).append (ModeRow.Ranked.leaf (j:=56) (ids:=BetaPrefixes.p331) input14 (by decide +kernel) h14))))).append ((((ModeRow.Ranked.leaf (j:=57) (ids:=BetaPrefixes.p331) input15 (by decide +kernel) h15).append ((ModeRow.Ranked.leaf (j:=58) (ids:=BetaPrefixes.p331) input16 (by decide +kernel) h16).append (ModeRow.Ranked.leaf (j:=59) (ids:=BetaPrefixes.p331) input17 (by decide +kernel) h17))).append (((ModeRow.Ranked.leaf (j:=60) (ids:=BetaPrefixes.p331) input18 (by decide +kernel) h18).append (ModeRow.Ranked.leaf (j:=61) (ids:=BetaPrefixes.p331) input19 (by decide +kernel) h19)).append ((ModeRow.Ranked.leaf (j:=62) (ids:=BetaPrefixes.p331) input20 (by decide +kernel) h20).append (ModeRow.Ranked.leaf (j:=63) (ids:=BetaPrefixes.p331) input21 (by decide +kernel) h21)))).append ((((ModeRow.Ranked.leaf (j:=64) (ids:=BetaPrefixes.p331) input22 (by decide +kernel) h22).append (ModeRow.Ranked.leaf (j:=65) (ids:=BetaPrefixes.p331) input23 (by decide +kernel) h23)).append ((ModeRow.Ranked.leaf (j:=66) (ids:=BetaPrefixes.p331) input24 (by decide +kernel) h24).append (ModeRow.Ranked.leaf (j:=67) (ids:=BetaPrefixes.p331) input25 (by decide +kernel) h25))).append (((ModeRow.Ranked.leaf (j:=68) (ids:=BetaPrefixes.p331) input26 (by decide +kernel) h26).append (ModeRow.Ranked.leaf (j:=69) (ids:=BetaPrefixes.p331) input27 (by decide +kernel) h27)).append ((ModeRow.Ranked.leaf (j:=70) (ids:=BetaPrefixes.p331) input28 (by decide +kernel) h28).append (ModeRow.Ranked.leaf (j:=71) (ids:=BetaPrefixes.p331) input29 (by decide +kernel) h29))))))


end Seven.GateBits.BetaIrreducible29Rows16
