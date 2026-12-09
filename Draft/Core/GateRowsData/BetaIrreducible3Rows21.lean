module

public import Draft.Core.GateRowsData.Suffix21122
public import Draft.Core.GateRowsData.Suffix31211
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.BetaIrreducible3Modes
public import Draft.Core.GateRowsData.BetaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.BetaIrreducible3Rows21

def input0 : Chunk := ⟨1,
      wordBlock 18 60 0x723c9ca7472e3294e9a7572a559a9586ace2b052ec173b31b116d646441195b470b51d94476b12636499d926f14a56d2c644b6954636519d94749530b5902e642b59910666499b5c68075ab61700adc0ad706b5ca8972d2e911ba52a29cd2a744a9d94a81daa11bab192ada5b01dac0f6b1326cdaa66b46cd4c4a4692da2683daada2b1526cdac ++
      wordBlock 18 52 0x724c2cd0aa95c5ab9c49cc9c0ce521c1aaa1a93c6c508b33a919124646d901d6644d9a1b66c6daa1b6ac6dab5b6ad8dc035700da901da40ae942da56b69d95a76b6a01ea80cea036b00d6c42db1236c4a9b16b6cc2db32b51751462a126b14a2612ca5522214c6c6435990ee66a65aae16abc5c8ca⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : BetaIrreducible3Modes.m1656.check models[3]! input0=true := by
  apply ModeRow.check_shared (columns := Suffix21122.fits)
  all_goals decide +kernel

def input1 : Chunk := ⟨3,
      wordBlock 18 60 0x934aaa561b052ec173b31b014a8056b418d20656c1992089c022f608d9023a40a460295b10bd84488113261a1b86d721c2d876521dac888da22f68a86e2b61909c242f692a264c2da407a911ba52a29cd2a7652a01da81daa0f6a846eac64b01dac0f6b36aa2d1ab353014a90606c281b108d8442d8744a2b1b8b68a4274a456e94a9ab68ac549 ++
      wordBlock 18 51 0x290560654ea09da8694141d0604ead5c1252e2ae18b2964a0ba41ba9528a7152c12bb11a019130899844891123444ad876561dad8899a2274889da2a64a40ae942da56b69cada76569dadb10b6c48db12a6c4adb30b6ccad048b814e90556424350a668437410eb0482b84c621a9986b464b0b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : BetaIrreducible3Modes.m1656.check models[3]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix21122.fits)
  all_goals decide +kernel

def input2 : Chunk := ⟨7,
      wordBlock 18 60 0xa9586ad1ab052ec173b31b31394c4eb316a9c5d47219dc9ccb4374d1e29901e642b5991066461999266d71a0356a991ab61700cdc0ad706b5ca8972d2e902ea52a29d12a7652a076a83daac64b01dac488b1326cdaac40bb111bc456f16d6c5c4b201dc846f2260c8d9326f1d1a259ad16a3ca9559b353327a2d0eb198d2683daada2b152723a4 ++
      wordBlock 18 32 0x7282eac25c58599a1b66c6daa1b6ac6dab5ba406e9c2da72b69dadb1236cc2db32b72266c98db2676d00b74636d19db46f6643599a996a669c8ca723c9ca7472e3294e9a7552a559⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : BetaIrreducible3Modes.m1656.check models[3]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix21122.fits)
  all_goals decide +kernel

def input3 : Chunk := ⟨8,
      wordBlock 18 60 0xc867721a5c9ccb47aa052a015ad06348195b06648226008bd823640a460295b1122044c91152445ad8686e1b5c870b61cad8734a1d94888da2a1b8b696427092a264ac9930b64cad936ab10adc446f115bc5b5b1712c846f215bc89c32364c9bc74033d02b74689d1b2b46f2d1d2727a2050b4181b088d84236109d21b1b8ac6e2da292d3311ad ++
      wordBlock 18 33 0x141d931b013941252e12d69282c1913089d844ad876562266889da2b638b193102bc99db4636d19db46ce053a415590907424350a3c8299a10eb0482b86a661ad192c2f1394c4eb31751⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : BetaIrreducible3Modes.m1656.check models[3]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix21122.fits)
  all_goals decide +kernel

def input4 : Chunk := ⟨10,
      wordBlock 18 60 0xc86974374d1e28942d256b496d625c489a1b26c6ca6f12a86cab1b2ad64ab612ae90c42d316b4c63631bc8cb4b4606d19104656d1c2d476511dac498d9295b4b1914636519d946f251d254daac42b7111bc456f16d6c5c4b211bc89832364c9bc7402bd02b746ca329d116a9d0eb094a925b44a67632d3116d1472b54cadc46b723a4d06b74274 ++
      wordBlock 18 36 0x523289a992999916164b0752c25c82772761d05ccc48d312b4ca894734946cec807b2236c89db22f6c98db2676d00bb4035d08db42f6d1bd89a5c29cc8cb8c462a128985222148a8531b14d4cc4e53219d⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : BetaIrreducible3Modes.m1656.check models[3]! input4=true := by
  apply ModeRow.check_shared (columns := Suffix21122.fits)
  all_goals decide +kernel

def input5 : Chunk := ⟨14,
      wordBlock 18 60 0x8f4aa5b1397056621e98b18b42d2d2a4bb6135204d50035b44d6f135c48e48539234e50039b28eb1b3ad7139024f1913d644f6893daa559d956f15610159035644d66ca5a06d68405a469695b8c91a32808ed863cad8f6aa5236949d2528094bda5cd2989126ac99ad326b5c399195c858ec0cba6439100e6ce562015d9559a2633008ed8e5d95 ++
      wordBlock 18 43 0xb4602d1a0d4704e2a168885a262531094cc263182dea8e78a3ae7157715650d5d545b57232268cb1a3ae18f3a8d6f239220e7495644159925734a32608ee923dac2d998ba23350d4d585369d0ea443a97136a94e0ad394355a0556b15983a3a23⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : BetaIrreducible3Modes.m1656.check models[3]! input5=true := by
  apply ModeRow.check_shared (columns := Suffix21122.fits)
  all_goals decide +kernel

def input6 : Chunk := ⟨15,
      wordBlock 18 60 0xb7552ed4c4e4093c2d4f1913da24f6a95636559d956f159b2967495a06d68405a409b02e6c6b5b8406e201b9026e991bba4740cdd8407640dd91376649e01d7a101e91a7aa25eb5cac0bab481ad402bda2af6aad033b43dad500b734add94b9102e4c957216b1635620166896c0adb9036ed8dd03576349e01e7ab26b02baf592d035b807ae549 ++
      wordBlock 18 48 0x5b61158b0b96353c855a2216898b561537615604d59535b571da7476a05e08d7a609e99a7ae31eb9cac19ab4e9564415912573495d125a461d9107a462b4a8ad2b6bdacb922136a94e50d568155ac55c15598396c856c3b9bae1742d5dad176bc5e8caac4aeb561b45ced541⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : BetaIrreducible3Modes.m1656.check models[3]! input6=true := by
  apply ModeRow.check_shared (columns := Suffix21122.fits)
  all_goals decide +kernel

def input7 : Chunk := ⟨17,
      wordBlock 18 60 0xb7552e05ebb532ed5c0c91833640ce9034a90d6b439021491052f61520458d21664862441921464c91a40a32468ca023c2d8f2b63da28f6aa524494bda5d949891262809aa266ac99ad72b02ead402bc64af68abdaab40ced076b5102d481b5402dd12b846ee4400e0ac5435ac58c3903148d8548518918681b8ed8e53009ac6edd95b807ae549 ++
      wordBlock 18 39 0x25d859ae32e51894c42d0b5b9564539418e10658d1a66a3ae1968ce6c8db444c3260149c059101922068801a4623260949c2b4a8ad2b6e4880c8b85833190363a238f4aa5b1397056621e98b1a6d1aac4aeb541b45ced541⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : BetaIrreducible3Modes.m1656.check models[3]! input7=true := by
  apply ModeRow.check_shared (columns := Suffix21122.fits)
  all_goals decide +kernel

def input8 : Chunk := ⟨21,
      wordBlock 18 60 0xd4e536384d9e29b02e6c2b5b8406e991bba4740cdd88076649e8407a201e9027aa25eb4c7ad72b440ad206b500af192bda2af6aad033b41dad500b734add12b8076e440b9327302eccc033364d49135280d4c0356d1d5bc75712d8077611bd8a036689d9d25e0ceac58f51956ed8dd0f676349eac9af592dd95b856ee549cc6b733a4d5e4b66ce ++
      wordBlock 18 36 0x7a669ea5cad3a6bd2ad4dd356b176441e9187a46dea1b7ac6deb59ad2a2b4adaf0b6bcadaf6b2e488cc9835270d49db5636d59db56f26e309bae174655dad17a32ab561b5506dd54b833aed4ccc58f37a2⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h8 : BetaIrreducible3Modes.m1656.check models[3]! input8=true := by
  apply ModeRow.check_shared (columns := Suffix21122.fits)
  all_goals decide +kernel

def input9 : Chunk := ⟨22,
      wordBlock 18 60 0x96c4e5c159887a6d1acc4af3163cde8b37aad42d75394d8677678a0c99833640d2a435ad0e40852741520459921891064c919524695b8f0b63cad8f68a5244949d252f69734a5d9498a026a1b9ab266b4c9ad73302ecc99b3280ccc035033d49135300d5b47601dd846f615bd8a00382b150d63b03d465462461a06e33009891a6b1bd40d75792 ++
      wordBlock 18 33 0x23cea9b32b36a9d5dc7608d0e10058401922065001a10068801a46232608ee923c64949c33260d49c35276d59db56d2d5bc832260c8b83943156145813160cc640d190763a238f4aa5b03⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h9 : BetaIrreducible3Modes.m1656.check models[3]! input9=true := by
  apply ModeRow.check_shared (columns := Suffix21122.fits)
  all_goals decide +kernel

def input10 : Chunk := ⟨24,
      wordBlock 18 60 0x5b2373163cdeab50b5d4e53619d2d0b4b4a92d400b5ad2ed84bba435204d6d135bc4d71239214e50039b28ea1b3ac6ceb4c4e4093c2d4f1913d644f6a9567655bc558405644d681b5a1016902cc0bb30adcca033300ccd935033d49135280d4c0356d1d8077611bd856f6244d8c0366cad9d24e646d4654b4403910138804f2b5588059b3b33a4 ++
      wordBlock 18 33 0xd4704e2a16888cc69536664dd8557715654f5374d8d70e4883ab24eb594f6b15992573496918cc9835270d5bc8b6662e88cbb03350d4da743a910ea5c4e0ad394355ac55c15598396646⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h10 : BetaIrreducible3Modes.m1656.check models[3]! input10=true := by
  apply ModeRow.check_shared (columns := Suffix21122.fits)
  all_goals decide +kernel

def input11 : Chunk := ⟨0,
      wordBlock 18 60 0x498392d5c500b9403553056102b8807a44c992bc49910276b0c79231ea8ca334759120354898122704b07549738489a12ee8ab2640339122244a82a6691b5950dd214e9256b497922a88cab9c31034c60e318d918134656d1c154a56d2d64518394771870561cea8889a22f68a88e4ac9932b49528258589b9c314a118584a1612c2588ac242b0 ++
      wordBlock 18 16 0x4458e20ce90054c99244d9224c932e5117618b32897aa266489b1328078c035440ad2364⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h11 : BetaIrreducible3Modes.m2628.check models[3]! input11=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input12 : Chunk := ⟨1,
      wordBlock 18 60 0x912a64af124078991026e90a41d29614c500314c0c712336a9106e4807520354898128704ad654173521014850521a149738489a12a084b5a201d8b076403393348a7a22b68943745315214a985b461aa1256b497122686caa1b2a88caba4318d9195b4b59147718734a22268a88e42f6932b4c732459591850461611c6c4a16222a08aa862ca5 ++
      wordBlock 18 20 0x32440c93232c4d126889284a93285aa4941d25ea89b1328078c035310d52364499992d5c500d6201e900d642c6⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h12 : BetaIrreducible3Modes.m2628.check models[3]! input12=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input13 : Chunk := ⟨3,
      wordBlock 18 60 0x8a82e44e992bc49910294c0a58d29694c02b32ccd102e458b91840475912035489c12749500cd4270520ad484052141495384ac212d684b9a12ee882d626f18ab262af1900ae403390aa2448893348a78a509d14d54853a61ae18b3a8942d25e48c42d31634c6364b5914749873aa22e688bd8c7324595918504755222b08ab8642b032e322ce2 ++
      wordBlock 18 20 0x4458e20ce2a629202e4a0ad136488aa2248889324902b26c4ca03629838c035440ad2274498392833500ba102b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h13 : BetaIrreducible3Modes.m2628.check models[3]! input13=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input14 : Chunk := ⟨7,
      wordBlock 18 60 0x489992274489d926664a50d2d5c9123644a9912b64af1932349ba429420a51829694c13332ccd106e459b927495214148705250e128084a8212c6882762c9d90aa24cd229c28a91a2b689427452d314c54852a616d186a84971226c6caba4499d92c6451d261cd288bda4a89932b4c50831c28c73232c2d1656461411c54471b222a08aa662aa1 ++
      wordBlock 18 17 0xc930449a1414b8435a248d89260a9322b469426c529d2149985aa497aa2644c991a2646c9b13⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h14 : BetaIrreducible3Modes.m2628.check models[3]! input14=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input15 : Chunk := ⟨8,
      wordBlock 18 60 0x508d9475192bc64c8d254009ba429400a50829634a5a531e48ca33458b91d5c4759120355254e12a884ac212d684b9a12ee8827626f18b276402b900ce42a891220a78a2a4694d54853a61ae1250b4979226c6ca6362ac6caba4310b4c58d3183919534656d1c2d51839463651d2622e688bd8c78a4755222b08aa6642b032e31175186a662ce2 ++
      wordBlock 18 14 0x30655116344d9222a889260ad1a240acc035440ad22364983928334b5714035⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h15 : BetaIrreducible3Modes.m2628.check models[3]! input15=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input16 : Chunk := ⟨10,
      wordBlock 18 60 0x264409dac29400a508304acc79231ea8ca33458b91d64480d5226049d2528704b07548135216148705252e1226848ba128088a622c9d900ae428029c28a99a32e71437452d314d4c256b497922a88cab9c316b4c6364604d195b470552d6451d261a1b870562226888da2a1b92a264c2d254a0961631420c52831c2918584a1612c258aa662c25 ++
      wordBlock 18 20 0x4458e401532649136445d8497aa266489b1328078c035440ad26664b572102b840b61a238807a4035912264c15⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h16 : BetaIrreducible3Modes.m2628.check models[3]! input16=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

theorem span1656 : BetaIrreducible3Modes.m1656.Ranked models[3]! BetaPrefixes.p33 1 12 :=
  ((((ModeRow.Ranked.leaf (j:=1) (ids:=BetaPrefixes.p33) input0 (by decide +kernel) h0).append (ModeRow.Ranked.leaf (j:=2) (ids:=BetaPrefixes.p33) input1 (by decide +kernel) h1)).append ((ModeRow.Ranked.leaf (j:=3) (ids:=BetaPrefixes.p33) input2 (by decide +kernel) h2).append ((ModeRow.Ranked.leaf (j:=4) (ids:=BetaPrefixes.p33) input3 (by decide +kernel) h3).append (ModeRow.Ranked.leaf (j:=5) (ids:=BetaPrefixes.p33) input4 (by decide +kernel) h4)))).append (((ModeRow.Ranked.leaf (j:=6) (ids:=BetaPrefixes.p33) input5 (by decide +kernel) h5).append ((ModeRow.Ranked.leaf (j:=7) (ids:=BetaPrefixes.p33) input6 (by decide +kernel) h6).append (ModeRow.Ranked.leaf (j:=8) (ids:=BetaPrefixes.p33) input7 (by decide +kernel) h7))).append ((ModeRow.Ranked.leaf (j:=9) (ids:=BetaPrefixes.p33) input8 (by decide +kernel) h8).append ((ModeRow.Ranked.leaf (j:=10) (ids:=BetaPrefixes.p33) input9 (by decide +kernel) h9).append (ModeRow.Ranked.leaf (j:=11) (ids:=BetaPrefixes.p33) input10 (by decide +kernel) h10)))))

theorem span2628 : BetaIrreducible3Modes.m2628.Ranked models[3]! BetaPrefixes.p331 0 6 :=
  (((ModeRow.Ranked.leaf (j:=0) (ids:=BetaPrefixes.p331) input11 (by decide +kernel) h11).append ((ModeRow.Ranked.leaf (j:=1) (ids:=BetaPrefixes.p331) input12 (by decide +kernel) h12).append (ModeRow.Ranked.leaf (j:=2) (ids:=BetaPrefixes.p331) input13 (by decide +kernel) h13))).append ((ModeRow.Ranked.leaf (j:=3) (ids:=BetaPrefixes.p331) input14 (by decide +kernel) h14).append ((ModeRow.Ranked.leaf (j:=4) (ids:=BetaPrefixes.p331) input15 (by decide +kernel) h15).append (ModeRow.Ranked.leaf (j:=5) (ids:=BetaPrefixes.p331) input16 (by decide +kernel) h16))))


end Seven.GateBits.BetaIrreducible3Rows21
