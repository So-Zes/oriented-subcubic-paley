module

public import Draft.Core.GateRowsData.Suffix32111
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.BetaIrreducible12Modes
public import Draft.Core.GateRowsData.BetaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.BetaIrreducible12Rows1

def input0 : Chunk := ⟨52,
      wordBlock 18 60 0x873aaa09da942013a406648199508d9023a40a460495b1264a1cad88bda2a608aa222cad90bda4cada43da94a8a734a9d12a744ea01da81d2a076a9102a4c9a9402c440b1326ccd2b344ecdaa04ed0156b095a444488481a1c95a86d6a448ab48ec1b20a67443738aa862ae18b0962ca5a4172906ea43bac1331152e423392a224c2b86b7ac448 ++
      wordBlock 18 10 0x1214048d187648244812240146884b1a1a2686a821ae6⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : BetaIrreducible12Modes.m1074.check models[3]! input0=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input1 : Chunk := ⟨53,
      wordBlock 18 60 0xa8672a40d09236a48db33442448051a21a2686b9a1ceaa9422cc5008d8c2364116b61b5c88a162da590a024cd2a71829d94b1222ccd210ed444488481a4c90a837aa44810dce22b08aa662c258b2962ce19282e905ca43ba9c50a71529c6ca74a2c133b1422cc68b33aacd2808e961ca8908ce9d10055b023b586b7a1c908ab6690deab482c448⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : BetaIrreducible12Modes.m1074.check models[3]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input2 : Chunk := ⟨54,
      wordBlock 18 60 0xa8276a5080656c199208980227008d90295b109c04549116b4495b84a021cd288a1642809334a911ba511a9500a71829d94a8076a076a9402c033b03c6c4c9b133acd1304ed043b51112045691236a4c90935ae9d20a912014ee0a6762c258b296905ea53ba9c54a71b29d28b04c815ac08e961ca8888d64c2b932a2c0f287242a0d9ab482c448 ++
      wordBlock 18 4 0xa73882448051b8289d⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : BetaIrreducible12Modes.m1074.check models[3]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input3 : Chunk := ⟨55,
      wordBlock 18 60 0x86e722ae690b0aa05ca8276a0b5a8676c46e04e90191006648226008d9023a40952425ad0a460427011324454912348499284a022233888da226088bda2a1e90a024ace92d2e9446a8076a035a81d2a076a846ec02bb03c6c4c906240232008ed025698481a43b2a86d414ee88a8222b09282e905ea41b2946ea53bac12bb04cc18d6908cc43b2 ++
      wordBlock 18 18 0x8ad304850b02c449108ad722ba4b12244890051b8185606260258d0a16028981260a12a08689a1ae6⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : BetaIrreducible12Modes.m1074.check models[3]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input4 : Chunk := ⟨98,
      wordBlock 18 60 0x6a9329d22d1a45aa5ca74ab46b1640b991aa66649999566999c03372d2e942ea511a9cd2a744ea074ab696c033b03c6c4c9b133acc2bb334acd13c446b111bc5b5b201dc846f215cc8d8f2364c98d7268dc9d2740f2d08cf4303d1a35916c66255c16b7293aa1b5ab48ec1b2c437b20d9641b99b9c682c5a89d6a67694eeb04c9a1b5706cb416b ++
      wordBlock 18 14 0x66899ab8c7204dc953a738aa40da9636cc13c489b12e6c983747516ad9346c9⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : BetaIrreducible12Modes.m1074.check models[3]! input4=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input5 : Chunk := ⟨99,
      wordBlock 18 60 0xb36b5ca0b6a999aba472d2e9c60a7652a0f6ab696c033b03dac500c407b102ec85732363c8d932688d0a0346f2d1c41916c705adc890a837aa448c437b1320641b99856662619a5e66e71a8586a26290eea71529c68a71b29d28b04cec508b31a322a5c8ad72730d04af4373d1c2b4730d1cca9d10c5c43468866242ad20b1123116cc8c83416b ++
      wordBlock 18 2 0xa9036adad⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : BetaIrreducible12Modes.m1074.check models[3]! input5=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input6 : Chunk := ⟨101,
      wordBlock 18 60 0xa86759b5c6a991ab616ae92942ea744a9d94a8076ac64b03c6c4c9b133acd12c40bb1280c4c0316d6c80772260c98d7268dd02a740add0c034302d1a3746f2d1d25c1b572242a1b5c4c834169d19234690641b9985666179989868675a8586a261aa996aa86905ea51ba94eeab386cd2ac5d53209dd1ac34730c5c419890686d690dec5a432320 ++
      wordBlock 18 4 0x6ad91cb49c9d31c850⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : BetaIrreducible12Modes.m1074.check models[3]! input6=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input7 : Chunk := ⟨105,
      wordBlock 18 60 0xb314312a0c585b2225c8dd32708d0ad5981e666499a606a205ab596ad85c88072649cb4ba51129d94a9102a4c9ab696c42bb1326c503b34431280c4c031364c5b5b2235c8d932688d0c0346cad1bc9c890a7482a448c4c83469066159985e66a61aa586aa61aa99a71a29c6cb14aecc68c9ac32730d1cc347326a981ca88a7441989072922ad20 ++
      wordBlock 18 18 0x7204ea40dc48999b5b7286dcb5bab0b6adadb36b716f6c9bdb463672669ca0ba54aeac25b102ec4e9⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : BetaIrreducible12Modes.m1074.check models[3]! input7=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input8 : Chunk := ⟨106,
      wordBlock 18 60 0x72d6e9d92c9d32a19da942310eed1ac74771669819b5c72101cb4ba50ba9cd2a744a9d94a9402ac64b03c6c440b1327101ec40bb16d6c5c4b201dc98d7268dd02b74689d1b2b46f2d1c4b4749706d5c890a86d74169641b99a9868675aa586aa61aaa0a417a946ea53ba9528a71529c6cab386c508b14aecceac5d51aa6066241a1b57292290de ++
      wordBlock 18 2 0x7204dc913⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h8 : BetaIrreducible12Modes.m1074.check models[3]! input8=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input9 : Chunk := ⟨108,
      wordBlock 18 59 0x29ce2c489b12e6a764aa508c44a991aa66999cb4ba40ba9d12a744ea0f6a9102a500ab696c033b334acd13c40bb111ac4d93201dc80d72364d02b742336a921c890a837aa1b5a912310de641b99850669799b9c682d5a99d6a961aa986aa8690eea54a2c133c82774132d0ccf4373706a9ca88c45719890686d5c1b27292290deb1123416b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h9 : BetaIrreducible12Modes.m1074.check models[3]! input9=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input10 : Chunk := ⟨112,
      wordBlock 18 60 0x8689a1ae69304f106ec44ab1656d1ac412f604d9018d20656c19920665422f608d8c23a40932425ad0a56c42f61132444ce116b448d2870b61cad8734a2233888da22f68a86e2cad908da4cad936ab101ec446b111bc5b5b201dc85732363c98d7268dd0c0f4689d1a3747498481a1c958ab7814ee0a67443738b0962ca59282f209dd0ccf4373 ++
      wordBlock 18 18 0x8768b1226c8173260dd1d4419120899022748764a1daa8a9932264c8c0c12e6051b8258d10ccc4953⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h10 : BetaIrreducible12Modes.m1074.check models[3]! input10=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input11 : Chunk := ⟨113,
      wordBlock 18 54 0x931432648051a0285810cce1a2686b9b106ec43bb23730664829188b0b62c60c40bb111bc856f215cc9a2023200a3784448888162ade9080e4c90c4c834648d1a4222b58b0962ca590ac24a0bc9cc3412bd0dcf4708d1c2b47300635823a510bca1a1e872a24233c45731710055b018de08ed61c90c5a432320⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h11 : BetaIrreducible12Modes.m1074.check models[3]! input11=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input12 : Chunk := ⟨114,
      wordBlock 18 60 0x51b8285810cc21c50871a22a58c41bb1616c595b47710644029181132445ad8686e1d94876b22c60908d6427092b264c2dc407b102ec4c031364c80772364c98d7268dc9d2740add0c034689d1a37474908c8043b511122220588ed64c90c437b1320053ba1a988aa622ae18b0962ca5c9ad742b0d0cc32159055b028d9115ae1c908ab672320 ++
      wordBlock 18 2 0x95321c60⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h12 : BetaIrreducible12Modes.m1074.check models[3]! input12=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input13 : Chunk := ⟨115,
      wordBlock 18 60 0x8489a12a084b9b105ec41bb2708d1dc419100646022600952425ad0a4604270113244549116b448d21264a12368734a1d94888da2260889c22280909c2428092a264ac9c40bb201dc8983268dd02b74302d1a37471008c8028de8481a43b2c4c832169d192014ee8b28642b0933ab1754c8267209dd1c2b47320635a42f2c5c4018dec5a432320 ++
      wordBlock 18 8 0x8ad722da493347274cc9920146e0a1604330⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h13 : BetaIrreducible12Modes.m1074.check models[3]! input13=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input14 : Chunk := ⟨116,
      wordBlock 18 58 0xc499b2648051a043308489a12e686a821cea8a9624c1306440199208bd84270870b622368a9822ac98b697115bc80772035c89832688d0c08156b08c80444890eca4a48c45af1320d1920299d86a6222b08aa622aa18b0964a0bc827720b5c9cc3412bd05cf46b0d1c23470ad1cc018d610bca42f292a2317100637b1690c8c83416b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h14 : BetaIrreducible12Modes.m1074.check models[3]! input14=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input15 : Chunk := ⟨117,
      wordBlock 18 60 0xa1604333111a212c68689a1aa086b9a1ceac41bb112bc59532774d0d0f46b1052a019100646022f608d9023a40952429181132612f68734a1d94876b222368a86e2a608aa2242f6932a64cd2936ab102ec5c4b215cc8d932689d00af4689d1c4b474904ed0256911122120692920437386a622ca1c5d5326b1d04af4333d0dce423392a2028d9 ++
      wordBlock 18 14 0x942028400a4021daa8b6931266c9d334276091222a48c48181468054a01850⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h15 : BetaIrreducible12Modes.m1074.check models[3]! input15=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input16 : Chunk := ⟨118,
      wordBlock 18 60 0x8ad731260c9d302448051a0152810cc04508871a21cea9304c18d20656c1992066542270109c045ad1234a1d94889c2423592a264ac9c446b1300c4d93201dc8d934033d056f4270d1a2746f2d1d2413b408c8043b511122220588ed64c90c45af13200a6762a998b0962ca5c827722a0c8a9722b5c8cc3412bd1c2a4aca930ae1c908ab67416b ++
      wordBlock 18 3 0x25088a9721daa⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h16 : BetaIrreducible12Modes.m1074.check models[3]! input16=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input17 : Chunk := ⟨119,
      wordBlock 18 56 0xc499b2648051a015280a16043308489a1a588a9631616066482918116b62c2d8b1824270930b71364c8d932688d0c0b467008c80444888ed643b2929224c90c4c83469088ac22a988aa662c259282f22b5c9cc34708d1c2b4730d1cc818d608e9429591152e1ca890bcb4688055b018de08ed428d9115ae1c90c5a432320⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h17 : BetaIrreducible12Modes.m1074.check models[3]! input17=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input18 : Chunk := ⟨120,
      wordBlock 18 60 0xa50444681142c4528114ae1a5c86a821c6c873aa2a238a963105ec41bb1616c595b2774d1ac746b5d1dc415ad0644019180656c2549096b429181256e1a1b8734a1d948a9822a8892b264ca99334a4daac407b102ec5c4b201dc98d7268dd1a27468dd1c481890095a4444886b6b1695d05a414ee86a622ce19282f2099c9ad429591152c456b ++
      wordBlock 18 23 0x2508121404913869821daa8ad722d648b6924cd19364b2676c9d33402dd00bb4676091224c91051b814c6054a01850096342858⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h18 : BetaIrreducible12Modes.m1074.check models[3]! input18=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input19 : Chunk := ⟨121,
      wordBlock 18 60 0x8489a12a0873aa4c13c9c2019100664829180a56c4270870b61dac888da2260889c22c2d8b6964236909c2428092a264ac9932a64cad936ab111ac446f1280c80772688c9a274302d1c43474908c8028de8481a1ada875b243b2c45af1320d1920299d8b0962ca18b3864ceac5d53209dc9ac326b1c9cc34173d1ac018d6c5c4018dec5a432320 ++
      wordBlock 18 6 0x499a2b5cc4998132010cc04953⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h19 : BetaIrreducible12Modes.m1074.check models[3]! input19=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input20 : Chunk := ⟨122,
      wordBlock 18 60 0x1142e12c68689a1aa086b9a4c13c43bb112ad02d413a4052a018d206440199208bd8236408e9024c90a46044c9123484992870b61cd2888da2a1b8a9822ac98b2b642369334a4daac40bb10adc446f201dc80d7215bc85732363c8d93430308ed044489080e4a480a674437386a622a988aa862c25c827720b5d0ccf43731152e4a8886b7b116c ++
      wordBlock 18 11 0x2508c817048d1c89902448122431206051a0185010ccc4468⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h20 : BetaIrreducible12Modes.m1074.check models[3]! input20=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input21 : Chunk := ⟨123,
      wordBlock 18 60 0x912012e6051a0433311420458d8689a1ae6c41bb10eec44af12a0c59534343089c022f610bd845ad8734a1d948b0b62c609286e4ac99334b102ec446f1300c5c4b215cc9d27402bd0a034689d1d24232011122120693243132010dce22b08aa662c2590ac31754c8ad72330d04af42b0d0ccf4732056b023a5872a24233932a21ade8ab672320 ++
      wordBlock 18 4 0x8ae73205c092361daa⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h21 : BetaIrreducible12Modes.m1074.check models[3]! input21=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input22 : Chunk := ⟨124,
      wordBlock 18 60 0xc41b818d20656c1992089c02549109c044c9116b448d21256e12808734a1d9488a022c60932b64cd2c407b102ec446b111bc4d9316d6c80772364c98d7268dd00cf40f2d09c34280d0c034689d1a37474904ed043b5111204569888164c90c437b116bc4c831695c836414ee0a6762c258b28242b0c8267209dc8cc326b5930ae1c90c8c83416b ++
      wordBlock 18 9 0x2508d1d44254c876a82448051b84330871a24c13⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h22 : BetaIrreducible12Modes.m1074.check models[3]! input22=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input23 : Chunk := ⟨125,
      wordBlock 18 60 0x84a821a2686b9b106ec9c2013a406440191806648236408e902549096b42918113244549116b448d284a0222368898222f690a03102ec42b7201dc85732635c9a372749d00af468d04ed023200a37845698481a2ade90ecb1320d19234690053b8437388ac242b09282f26b1c9cc3412bd1c23470ad1cc018d6908cf17100637b116cc5a43416b ++
      wordBlock 18 8 0x1214347518ae932648051b8285810ccc4982⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h23 : BetaIrreducible12Modes.m1074.check models[3]! input23=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input24 : Chunk := ⟨140,
      wordBlock 18 60 0x253b89a2629834a78d2ae71260d4a675460e51dc54c135354f106ec43bb112ad1ac4942d26e90c42e318d4ca1b459d916d6470b5267649d252da5518d9467651d25495bc42b7111ac446f215cc8d9326f1c9d2740add03cb4303d1d2494062ac8cc7b5475ad27b5c5a5720d925858ca0b32c2d1616459592c25c8277412ad0ccd4c2b29ed54d6b ++
      wordBlock 18 13 0x11da226b99278dc4b98c68931bc51d12476491daa5364b2264d1b274691⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h24 : BetaIrreducible12Modes.m1074.check models[3]! input24=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input25 : Chunk := ⟨141,
      wordBlock 18 59 0xa40d2ae70c6b0c41bb10ee252a0aba431a20c7103286d1c604a0792d644b697102ec5b5b211bc85732363c9a20969029014ab234992310dec4c834690254a0961629cc0c52831c28c73031cc8c78a460591c50471511c684755128584b0954c68c8ad7412bd0dcf46b0d1c23470ad1cc34732256b1181ed1a211d6c519231690c8c83416b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h25 : BetaIrreducible12Modes.m1074.check models[3]! input25=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input26 : Chunk := ⟨142,
      wordBlock 18 54 0x26a80c6f1d1b27469129834aaa051dc548135314312a0c595896d632a212da5518d9474952101495bc5b5b2364c9a3740add09c34300d1a3747492ab64c40331ed527b54a36710dec4c8320d9254a096163282ccb0b458591858471411c68471b128584b097209dc9ad74330250b8ab184b180a7b5475b32320⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h26 : BetaIrreducible12Modes.m1074.check models[3]! input26=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input27 : Chunk := ⟨143,
      wordBlock 18 58 0x26c8894ee29834ab9c51dc7106ec43bb12a0c9c2347712ae90c68832c6919184b1912d6451d254840536ab201dd02b74302d1b2b46f2d1c4347122501896902ab651806463792d69c437b1320c83674169d1a40961631cc11816461591858471b11d544a163209dc8a8326b1250b89710499c12d61d1a20a7b531ec91d6c519232320⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h27 : BetaIrreducible12Modes.m1074.check models[3]! input27=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input28 : Chunk := ⟨144,
      wordBlock 18 60 0xc499b26482aa60aaa031ac14c13c595b2708d03a894a825e48a6362ad84c71032a2118d64656d2da5c456f1280c898096902ab6518de475ad26484a01547b25200f116bc4c834648d1a409528314acc73031e28ca0b32c2d18504a1612c25c827720b5c8a832730d04ab4173d1ac34730d1cc8c42b499c1281d4a567468831ec94648c5a432320 ++
      wordBlock 18 3 0x310eac4898aa88⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h28 : BetaIrreducible12Modes.m1074.check models[3]! input28=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input29 : Chunk := ⟨145,
      wordBlock 18 60 0x51dc5481352143106ec43bb1654d1ac494a825e48a50029bc4aa1e2ae90c4a832a21181b46101195b476b1267449bc528404b59146f2521014daac40bb111bc5c4b215bc85732364c9a272749d1b2b46f2d1d249ade26c80a7b42ab6528d951ecb10dec8c8cc5283282ccb0b461411c54475512771c5d532771d04af433325e50c42b2ac80c7b2 ++
      wordBlock 18 13 0x9ba231bc51cd2476a92da4c499b2264d1b25264cd1a449a262aa60ab9c⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h29 : BetaIrreducible12Modes.m1074.check models[3]! input29=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

theorem span1074 : BetaIrreducible12Modes.m1074.Ranked models[3]! BetaPrefixes.p331 30 60 :=
  (((((ModeRow.Ranked.leaf (j:=30) (ids:=BetaPrefixes.p331) input0 (by decide +kernel) h0).append ((ModeRow.Ranked.leaf (j:=31) (ids:=BetaPrefixes.p331) input1 (by decide +kernel) h1).append (ModeRow.Ranked.leaf (j:=32) (ids:=BetaPrefixes.p331) input2 (by decide +kernel) h2))).append (((ModeRow.Ranked.leaf (j:=33) (ids:=BetaPrefixes.p331) input3 (by decide +kernel) h3).append (ModeRow.Ranked.leaf (j:=34) (ids:=BetaPrefixes.p331) input4 (by decide +kernel) h4)).append ((ModeRow.Ranked.leaf (j:=35) (ids:=BetaPrefixes.p331) input5 (by decide +kernel) h5).append (ModeRow.Ranked.leaf (j:=36) (ids:=BetaPrefixes.p331) input6 (by decide +kernel) h6)))).append ((((ModeRow.Ranked.leaf (j:=37) (ids:=BetaPrefixes.p331) input7 (by decide +kernel) h7).append (ModeRow.Ranked.leaf (j:=38) (ids:=BetaPrefixes.p331) input8 (by decide +kernel) h8)).append ((ModeRow.Ranked.leaf (j:=39) (ids:=BetaPrefixes.p331) input9 (by decide +kernel) h9).append (ModeRow.Ranked.leaf (j:=40) (ids:=BetaPrefixes.p331) input10 (by decide +kernel) h10))).append (((ModeRow.Ranked.leaf (j:=41) (ids:=BetaPrefixes.p331) input11 (by decide +kernel) h11).append (ModeRow.Ranked.leaf (j:=42) (ids:=BetaPrefixes.p331) input12 (by decide +kernel) h12)).append ((ModeRow.Ranked.leaf (j:=43) (ids:=BetaPrefixes.p331) input13 (by decide +kernel) h13).append (ModeRow.Ranked.leaf (j:=44) (ids:=BetaPrefixes.p331) input14 (by decide +kernel) h14))))).append ((((ModeRow.Ranked.leaf (j:=45) (ids:=BetaPrefixes.p331) input15 (by decide +kernel) h15).append ((ModeRow.Ranked.leaf (j:=46) (ids:=BetaPrefixes.p331) input16 (by decide +kernel) h16).append (ModeRow.Ranked.leaf (j:=47) (ids:=BetaPrefixes.p331) input17 (by decide +kernel) h17))).append (((ModeRow.Ranked.leaf (j:=48) (ids:=BetaPrefixes.p331) input18 (by decide +kernel) h18).append (ModeRow.Ranked.leaf (j:=49) (ids:=BetaPrefixes.p331) input19 (by decide +kernel) h19)).append ((ModeRow.Ranked.leaf (j:=50) (ids:=BetaPrefixes.p331) input20 (by decide +kernel) h20).append (ModeRow.Ranked.leaf (j:=51) (ids:=BetaPrefixes.p331) input21 (by decide +kernel) h21)))).append ((((ModeRow.Ranked.leaf (j:=52) (ids:=BetaPrefixes.p331) input22 (by decide +kernel) h22).append (ModeRow.Ranked.leaf (j:=53) (ids:=BetaPrefixes.p331) input23 (by decide +kernel) h23)).append ((ModeRow.Ranked.leaf (j:=54) (ids:=BetaPrefixes.p331) input24 (by decide +kernel) h24).append (ModeRow.Ranked.leaf (j:=55) (ids:=BetaPrefixes.p331) input25 (by decide +kernel) h25))).append (((ModeRow.Ranked.leaf (j:=56) (ids:=BetaPrefixes.p331) input26 (by decide +kernel) h26).append (ModeRow.Ranked.leaf (j:=57) (ids:=BetaPrefixes.p331) input27 (by decide +kernel) h27)).append ((ModeRow.Ranked.leaf (j:=58) (ids:=BetaPrefixes.p331) input28 (by decide +kernel) h28).append (ModeRow.Ranked.leaf (j:=59) (ids:=BetaPrefixes.p331) input29 (by decide +kernel) h29))))))


end Seven.GateBits.BetaIrreducible12Rows1
