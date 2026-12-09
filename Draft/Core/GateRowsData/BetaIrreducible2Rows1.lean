module

public import Draft.Core.GateRowsData.Suffix31211
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.BetaIrreducible2Modes
public import Draft.Core.GateRowsData.BetaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.BetaIrreducible2Rows1

def input0 : Chunk := ⟨52,
      wordBlock 18 60 0x875924b5baa402c903066681b9c08dd04508114a045ad840ba1616882762b61900ae4b4ba40ba912ba64629d2aa76529daca8076a035a817aa076a89c2ac25b00aec033b09c014880542029100b654426012d8e1b4c909824b6393096a91004d101374096b4494312648499a8489a123684a022a8990a024a1ba41da95008b096905eb04ae2c15 ++
      wordBlock 18 9 0x1daa88dd018800923428800a40049021240e1b64⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : BetaIrreducible2Modes.m3492.check models[3]! input0=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input1 : Chunk := ⟨53,
      wordBlock 18 60 0xb216015ad0664823740a1602ae111324458d116b44b4b86d721cd28755220358ad664ac992d2e4cada734aa035a81daa858ab192c4c9b36a81b8c09b444b6385b3a1b4c8b65696ceab65412e604e1013a409614258d096b449828489a123684a0212a088a022ac98b2b69440a7192a440a91a2c4408b096905ea41ba9c6cb11a242a09288ecce2 ++
      wordBlock 18 10 0x11b4446c988dd04ae18b5501982121024b5ba9636c840⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : BetaIrreducible2Modes.m3492.check models[3]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input2 : Chunk := ⟨54,
      wordBlock 18 60 0x92342880b21001528066681b9c08ac02918113a445288407a10ee92b26901ea64629d94a8076a035a82d6a918ab296c02bb00cc148805b3829101098042a0909824aa1932969488a5b3aac15ab654138404e902585096b4498212648499a848da128084a8212b088a022ac990a0290f6a5102c44088ac22aa18b29642b0933aa906eb04ae2c15 ++
      wordBlock 18 3 0x46f1902b640b5⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : BetaIrreducible2Modes.m3492.check models[3]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input3 : Chunk := ⟨55,
      wordBlock 18 60 0x6440233008dd044e98407a102e843ba1b5c872b61cd2880762b5992b269d12a80d6a0b5aa162ac25ab192c02bb00cec076b13a4148805b3828500a440426012d8e26d1909824b63930969488a5b3aa91004b1812f604dd024c10932424e91230848d21256e122684ac212c68aa262c2da41daa440a9326c50088ac22c259282e905ea43baccea ++
      wordBlock 18 9 0x22b5c0640024400a400490390b1a9900b240ec913⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : BetaIrreducible2Modes.m3492.check models[3]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input4 : Chunk := ⟨98,
      wordBlock 18 60 0x6a991ab61700cdc17372a26912ba64629d12a74aaa01da8676ac64b00aec4e9b1bcb102ec43bb112bc64632035c856f2374cad8740add02d74689d1ac746ca65221ad957288e96ceab056c260c583b16ceca4434b63641d9c8587264a9076a9326a4e9a94a312b064179985866971a0b568675a858a417a9528b04aec528b33ab20b5d04af42b0 ++
      wordBlock 18 13 0x19daa6b1929712b1bc72b5cd03bb4a89692369266d244d901e666699dac⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : BetaIrreducible2Modes.m3492.check models[3]! input4=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input5 : Chunk := ⟨99,
      wordBlock 18 60 0x689c296d6a76b2a035a817aa330ab096ada5b36ab101ec80772035c8dd32b59cad8740ad70a81cb637368aa6d1b0982cda2c9b459076661019ba46a101a88072101c85072161c8807260a90f6a5402a468a9402c440b1402ccd2c4a0312a0c4c031374c82b72280d056f428064179906e66161aaa1a417a9468a71b2c133c8cc341736a14342a0 ++
      wordBlock 18 7 0x2c6d1a96b6c712b244f1226d244d901e⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : BetaIrreducible2Modes.m3492.check models[3]! input5=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input6 : Chunk := ⟨101,
      wordBlock 18 60 0xc4b1b12e6666499d94681d9ada5700adc0ad712a2a270a8cc2ada5b00aec488b13a6c6cac595b2035d02b744a8d1d274b4b65221ad9572d8dcda2a522296ceab1531488c583b1b4cd2d8d907666101a0ad6a101aa8972101c8507264a9076a5402a440a9306a4e9a9402c440c4ac31300c8c032689d0c0290eeb04cf20b5d0ac3473266e31a850 ++
      wordBlock 18 8 0x6768b22c6d0b9a9246a738aa58db1c4b1246⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : BetaIrreducible2Modes.m3492.check models[3]! input6=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input7 : Chunk := ⟨105,
      wordBlock 18 60 0xc923749136b69696d6ca26346f2d2d2dc2a07368aa6d1aa142c260c54231b4cc9b472910641d9984066991a1ad6a101a8806aa25c84072141c8807260a90f6a54029c64a9102a468a9306a500a9422c11bb1102c500b334b1280c4a831300c4cc31344c82b72280d056f4280d1c49906e66261aa996aa86906ea7152c133c8275a850a542342a0 ++
      wordBlock 18 7 0x19da2b1b472b4c64999a48da499ac913⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : BetaIrreducible2Modes.m3492.check models[3]! input7=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input8 : Chunk := ⟨106,
      wordBlock 18 60 0xa903712e6c9403495366649ada5702d5c4a8a446ec02bb00cec4a8b13a6c70ac446f16d6c80d72918cad67402bd02d744a8d1ac74b0bd2d2dad957368aa6d1ab6571508c583b4b63662019ba4682b5a88072261c992a5402a500a9422c11bb14031280c4c0320adc8a032300d0c019898682d5aa99a43bacceac82d722b0c9ac59b8ca5422cce2 ++
      wordBlock 18 9 0x1994367689995b6a54d9da47250dc9537256e9ce2⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h8 : BetaIrreducible2Modes.m3492.check models[3]! input8=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input9 : Chunk := ⟨108,
      wordBlock 18 60 0x676b1a270a40ba911ba44aea035a81daa19db00aec70ac407b112bc62632035c8dd32b61d12219b4c6a441ad9570981ca2372d8eac15b0983170aca4434b63641d99880686b5a88072161c8987264a9076a5402a500a9422a528b14031280c4c031344c4d931374c9d274280d0c034712661619a5c6a162905eb04aecd2ac8277412bd05ce9508 ++
      wordBlock 18 7 0x19daa685cdac647250f2b49d244d901e⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h9 : BetaIrreducible2Modes.m3492.check models[3]! input9=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input10 : Chunk := ⟨112,
      wordBlock 18 60 0xd256c1528056b4199a076501dac08dd02b5910bd844c9114a04daa8407a102e843ba1c2d873aa201d888da2a1b8ad67101ec40bb1918c80772374d1a2746cad1dc4148805b382d95109804b6385222160e8682e4226909824b63c5223160eca4434260d2d8c12f604d9013740932424e9096b622b08b0964a0bc82d722b0c9dc741738b0564a23 ++
      wordBlock 18 8 0x76482b5c8764a2b5c913a74226d244f491a⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h10 : BetaIrreducible2Modes.m3492.check models[3]! input10=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input11 : Chunk := ⟨113,
      wordBlock 18 60 0x1240f1226c54032485d14034913d256c146806160233008dd02da510cc04468136aa1a1b880d622368a86e46f2936ab105ec456f14a8c595b16d6c5c4b201dc80d72374d12a028500a4404b6389b47291004b1812f604e1013a40961448d2848da128084a8212c688a022cad90a0312a0c4c031374c8a034280d0c032771d1cca42a09288f42a0 ++
      wordBlock 18 4 0x768a1da28b1504500⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h11 : BetaIrreducible2Modes.m3492.check models[3]! input11=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input12 : Chunk := ⟨114,
      wordBlock 18 60 0x540025081140212468499a240dc54031636c9403491ad256c1898064602918113a445ad11bcb115bc64632035d00af44a80542016ce10982160e909824aa19368b160ec6d3012f604e1013a40932424e90961425ad1250e123684a0212a088a022a89c4a831300c8a032300d0c0222b08aa662aa18b29642b09282e4ceac827722b0d1c2b42a0 ++
      wordBlock 18 2 0xad332636⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h12 : BetaIrreducible2Modes.m3492.check models[3]! input12=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input13 : Chunk := ⟨115,
      wordBlock 18 60 0x8e902da510cc044e9133aa102e8765222368b696402b912a24cadc595b16d6c5c4b2035d00af44a8d1a274749d2d2c158d06e3029100b6544b638583a1b8c90b9a4ae192d8f1488c583b1b4cca44012c604b9812f604d9024c11230849531264a123684b1a12e68b0b71300c8c03430088ac242b09282f20b5c8ac32330d04cf42b0d1ccb2751 ++
      wordBlock 18 8 0x900b8178a8b5501440889032500d254c1992⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h13 : BetaIrreducible2Modes.m3492.check models[3]! input13=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input14 : Chunk := ⟨116,
      wordBlock 18 60 0x9bc44330114204528115244daa8407a102e8585a16d68686e1b9c882762270900ae427091bca4b4bc407b112bc585b1656c5b5b1898ca46014880542028500a4402d95852221b4cc5223170aca44012c604bd813440950425ad12348494384b1a22808aa2642809286f1330c4d132280c8c032749d056f4300d1c4a2a99d04af4133d1c2a2c15 ++
      wordBlock 18 15 0x246d1d1b46402ec656c248d0a4004913880b72485c92372500c94234913066682330⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h14 : BetaIrreducible2Modes.m3492.check models[3]! input14=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input15 : Chunk := ⟨117,
      wordBlock 18 60 0x8e9029180b6944270116361a1b8734a2035888da227092b27101ec417b16d6c6463201dc80d72270c8dd32918d1a2747490542016ce09b442d951098042e61368a16ce86e322d959089a426092d8e4da2c52231508d09834b6304d1013640932425410963448d21250e1226848da128088a0242809286f1300c4d931374c8a0343009288f2751 ++
      wordBlock 18 12 0x54001ba409400450092d6f2485d1d474953d256c1992076502374⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h15 : BetaIrreducible2Modes.m3492.check models[3]! input15=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input16 : Chunk := ⟨118,
      wordBlock 18 60 0x54a0199a0765044a8113244528116361616880762a1b900ae4ac9932b7101ec446f112bc54a31616c5b5b1918c80772364ca46344a8d1d274b4b05b38291012d8c4da285b3a1b8c89b46426092a864ae1c6d33291004b9824c909614258d1260a128084a8212e68b2b64280c4a031364c82b72280d0a03471288a822ca58b05642a09338b2751 ++
      wordBlock 18 13 0x2b4c8ae332b4c076484ae18b5502528121034480d246b4953051a014a8⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h16 : BetaIrreducible2Modes.m3492.check models[3]! input16=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input17 : Chunk := ⟨119,
      wordBlock 18 60 0x6460233010cc04468114204daa871b21dac88276227091bca4daac456f16d6c5c4b2918d02b744a8d1d24150806d3028500a442148889b46426092a871488c5423170aca44012c604bd8138404e902585096b448d21250c495b84a0212a084b1a22808aa262cad90a0312a0c4d132280c8c03430088a822aa18b2974133d1c2b473290a8342a0 ++
      wordBlock 18 12 0x902b7195b8b150248d8499a138486e92248dc92372500c94234913⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h17 : BetaIrreducible2Modes.m3492.check models[3]! input17=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input18 : Chunk := ⟨120,
      wordBlock 18 60 0x114204cea840ba1cd28b696402b912a314a8c5b5b1918c80d7402bd00cf40b5d12a34689d1ac4150805b381b8c0b65442e61368a160e8682e26d18b6564ae1c5423160e04b9812f604d1024c9093a4258d1250c49531256c4992848da128084ac212e688a022a898b0b64280c4c031364c8a032300d0c0222b08aa664a0bc82d722b0d1c2b2751 ++
      wordBlock 18 10 0x54004500c54032500d254f495b0664823a40a46044e9⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h18 : BetaIrreducible2Modes.m3492.check models[3]! input18=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input19 : Chunk := ⟨121,
      wordBlock 18 60 0x109c04330114a045498407a102e8585a1b9c87552201d89bc62a1b900ae427091bca4ac9936ab101ec54a31616c595b16d6c6463201dc8d9326f1cad874528d1b2b46f2d1d274b4b056341b4c09d4429100b6544b6385b3a26d192b864b63c5b3b291004b1812e604bd824c91254e12e684bda4a1bc4c031364d0c032330d04cf47328b0572751 ++
      wordBlock 18 18 0xad321da28ae332b4c8ae92402e8b55014400a4004903880b72500d1d474953054a0227008d902da5⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h19 : BetaIrreducible2Modes.m3492.check models[3]! input19=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input20 : Chunk := ⟨122,
      wordBlock 18 60 0xd244c199a06e701d94076b02374114a04549136aa1616880d62a1b92d2e4daac44af1616c5c4b1898c64632035c8dd32a99d122014880542029100b6544b639089a426092d8f1488c5423291004d9025410952425ad1250c499a8489a123684a0222808b0b64280c4a031300c4d131364c8a032300c9d274280d0c034712c9dc7412b8b0564a23 ++
      wordBlock 18 9 0x1daa054001900094002508114024b5bc92174903⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h20 : BetaIrreducible2Modes.m3492.check models[3]! input20=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input21 : Chunk := ⟨123,
      wordBlock 18 60 0xc58db4953d256c1858066481d94076b023740a16044c9116b61cd2876b220358a86e4ac9932b7101ec52a316d6c80772035c89c32364c8dd34270d12a34749d1dc74b4b06e3042e612d8e16ce86d322d959098316ce04b9813840932425850963425ad1260a1226848da128088a022cad90a031364c4dd322808b097277190a824a23c9d4742a0 ++
      wordBlock 18 7 0x1d92076ab42260660848408491b1226⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h21 : BetaIrreducible2Modes.m3492.check models[3]! input21=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input22 : Chunk := ⟨124,
      wordBlock 18 60 0x8e904468114a21616c407b102ec52a31918c80772035ca4634033d14a34689d1ac746cad1bc816ce0a4402d95109804da285b3a1a0b909824aa193297160ec5b3b291004bd8138404e9024c9093a42585126084992848da128084a8212f688a022a898ab2642809286f1280c4a8320adc8a03471288ac22aa18b29642b09282f22b08b05742a0 ++
      wordBlock 18 9 0x1da20764846f1d18db2616d244f491b054a0199a⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h22 : BetaIrreducible2Modes.m3492.check models[3]! input22=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input23 : Chunk := ⟨125,
      wordBlock 18 60 0x54002440094032500d244f495b06160191008cc0237410cc044e9133aa101e840ba1cad880762236c417b1656c5b5b1712c80d7215bd00af44a8d1a2416ce0a140426012d8e14888583a26d1909824b63930971488c583b291004b1812f60930424c9093a448c2848da12c6c4cc31364c8c034300d1c4a22b09282f20b5c9ac72771d04ce4a23 ++
      wordBlock 18 5 0x2b5c8ad722c5404cc01440⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h23 : BetaIrreducible2Modes.m3492.check models[3]! input23=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input24 : Chunk := ⟨140,
      wordBlock 18 60 0x26460a03528674ab9c2b094cdaa440b9195b4898122704b59141735282f105ec44af1918c846f2374cad6740b5d14a34689d1ac746ca2522096ce2682ca9102b6552616509814a2352d8f1488c5b3b2910d09834b6329034a5ad31e48ca1b459d948135256f20ad254a09616314a0ca0b4616127714a1612c25c82d7412b25838ca23458392c15 ++
      wordBlock 18 4 0x32b252266526489792⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h24 : BetaIrreducible2Modes.m3492.check models[3]! input24=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input25 : Chunk := ⟨141,
      wordBlock 18 60 0x5260b1226c9400901e276b0a035298d8aa1b2aa84ada5312a0cdaa4407919104ad67105ec41bb14a8c595b201dc80d740add12a346f22a44126564a4412c545288f4b6325400963626e90a50029614a5ad31400ca1b4610128405210148505216312a0c4c0320adc8a03415bd0a034300d1c491656461611c5449dc52c25c8cc341333288d2850 ++
      wordBlock 18 5 0x9da2276ab205e464014903⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h25 : BetaIrreducible2Modes.m3492.check models[3]! input25=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input26 : Chunk := ⟨142,
      wordBlock 18 60 0x276b0aa992b694c4a8316b4c63646461195b480d522604a4612b594b695402b518d94daac40bb2035c846f402bd02b740b5d12a34689d1ac496ce336891b4c509831488c5b389500258d89ba429400a50831401184049d2528404b0b548405250d495bc4a0312a0c4c0320adc8a034280d0c00ca0bc827720b5c8ac326b125420960e4583b42a0 ++
      wordBlock 18 7 0x12b4c489992b5c32a8512644499b1480⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h26 : BetaIrreducible2Modes.m3492.check models[3]! input26=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input27 : Chunk := ⟨143,
      wordBlock 18 60 0xc9958c91344d9312e6c9403495325e489d942b694c4a8464412270499d92d644b695478ac595b16d6c5c4b40add12a346f2d2d2c94882b654cda24b5512d9552d8f1488c6d334b63258d8a40d290b4a500459d9184049d2528404b0b548405214312b0c4c032300c9a27430031cc8ca0b4715320b5c8cc34133d0ac0960e26e31160e49d472751 ++
      wordBlock 18 4 0x47388c6b132b85178a⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h27 : BetaIrreducible2Modes.m3492.check models[3]! input27=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input28 : Chunk := ⟨144,
      wordBlock 18 60 0xc92372500c94234480d244c9dac2aa64cdaa44079195b489c12b59c44af1656c5c4b1898c9bc4948825c28a6d12b6551b4c4995929104b6571488c5c2b1b4c25400a42d29400a508294a0c50031e48ca1b32c6d184049d2528405204d4840521414943c4a031330c8a03411bd0a034300d1c48961626e70c50831cc91850c82772330d04ad2850 ++
      wordBlock 18 10 0x31b4546d1276a8c6f132a25199a2aa24c8134a4032485⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h28 : BetaIrreducible2Modes.m3492.check models[3]! input28=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input29 : Chunk := ⟨145,
      wordBlock 18 60 0x26d911943c92172500c94234500d1d449792280d4aa992ae911918489812270c417b109dc5b5b211bc8dd3468925220970a25e28a6d12b654cda245b3926d14b5512d95509814a235338b1508d09809500258d8a50029634c5003286d16365250d4953c4c031364c8c032689d046ccb0b4616127714a1612c25d05cf470a26e30ca2349d472751 ++
      wordBlock 18 6 0x31b47448532a2546c932b85178a⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h29 : BetaIrreducible2Modes.m3492.check models[3]! input29=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

theorem span3492 : BetaIrreducible2Modes.m3492.Ranked models[3]! BetaPrefixes.p331 30 60 :=
  (((((ModeRow.Ranked.leaf (j:=30) (ids:=BetaPrefixes.p331) input0 (by decide +kernel) h0).append ((ModeRow.Ranked.leaf (j:=31) (ids:=BetaPrefixes.p331) input1 (by decide +kernel) h1).append (ModeRow.Ranked.leaf (j:=32) (ids:=BetaPrefixes.p331) input2 (by decide +kernel) h2))).append (((ModeRow.Ranked.leaf (j:=33) (ids:=BetaPrefixes.p331) input3 (by decide +kernel) h3).append (ModeRow.Ranked.leaf (j:=34) (ids:=BetaPrefixes.p331) input4 (by decide +kernel) h4)).append ((ModeRow.Ranked.leaf (j:=35) (ids:=BetaPrefixes.p331) input5 (by decide +kernel) h5).append (ModeRow.Ranked.leaf (j:=36) (ids:=BetaPrefixes.p331) input6 (by decide +kernel) h6)))).append ((((ModeRow.Ranked.leaf (j:=37) (ids:=BetaPrefixes.p331) input7 (by decide +kernel) h7).append (ModeRow.Ranked.leaf (j:=38) (ids:=BetaPrefixes.p331) input8 (by decide +kernel) h8)).append ((ModeRow.Ranked.leaf (j:=39) (ids:=BetaPrefixes.p331) input9 (by decide +kernel) h9).append (ModeRow.Ranked.leaf (j:=40) (ids:=BetaPrefixes.p331) input10 (by decide +kernel) h10))).append (((ModeRow.Ranked.leaf (j:=41) (ids:=BetaPrefixes.p331) input11 (by decide +kernel) h11).append (ModeRow.Ranked.leaf (j:=42) (ids:=BetaPrefixes.p331) input12 (by decide +kernel) h12)).append ((ModeRow.Ranked.leaf (j:=43) (ids:=BetaPrefixes.p331) input13 (by decide +kernel) h13).append (ModeRow.Ranked.leaf (j:=44) (ids:=BetaPrefixes.p331) input14 (by decide +kernel) h14))))).append ((((ModeRow.Ranked.leaf (j:=45) (ids:=BetaPrefixes.p331) input15 (by decide +kernel) h15).append ((ModeRow.Ranked.leaf (j:=46) (ids:=BetaPrefixes.p331) input16 (by decide +kernel) h16).append (ModeRow.Ranked.leaf (j:=47) (ids:=BetaPrefixes.p331) input17 (by decide +kernel) h17))).append (((ModeRow.Ranked.leaf (j:=48) (ids:=BetaPrefixes.p331) input18 (by decide +kernel) h18).append (ModeRow.Ranked.leaf (j:=49) (ids:=BetaPrefixes.p331) input19 (by decide +kernel) h19)).append ((ModeRow.Ranked.leaf (j:=50) (ids:=BetaPrefixes.p331) input20 (by decide +kernel) h20).append (ModeRow.Ranked.leaf (j:=51) (ids:=BetaPrefixes.p331) input21 (by decide +kernel) h21)))).append ((((ModeRow.Ranked.leaf (j:=52) (ids:=BetaPrefixes.p331) input22 (by decide +kernel) h22).append (ModeRow.Ranked.leaf (j:=53) (ids:=BetaPrefixes.p331) input23 (by decide +kernel) h23)).append ((ModeRow.Ranked.leaf (j:=54) (ids:=BetaPrefixes.p331) input24 (by decide +kernel) h24).append (ModeRow.Ranked.leaf (j:=55) (ids:=BetaPrefixes.p331) input25 (by decide +kernel) h25))).append (((ModeRow.Ranked.leaf (j:=56) (ids:=BetaPrefixes.p331) input26 (by decide +kernel) h26).append (ModeRow.Ranked.leaf (j:=57) (ids:=BetaPrefixes.p331) input27 (by decide +kernel) h27)).append ((ModeRow.Ranked.leaf (j:=58) (ids:=BetaPrefixes.p331) input28 (by decide +kernel) h28).append (ModeRow.Ranked.leaf (j:=59) (ids:=BetaPrefixes.p331) input29 (by decide +kernel) h29))))))


end Seven.GateBits.BetaIrreducible2Rows1
