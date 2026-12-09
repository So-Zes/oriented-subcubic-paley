module

public import Draft.Core.GateRowsData.Suffix311111
public import Draft.Core.GateRowsData.Suffix31112
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.BetaIrreducible20Modes
public import Draft.Core.GateRowsData.BetaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.BetaIrreducible20Rows20

def input0 : Chunk := ⟨343,
      wordBlock 18 60 0x36c6cdd9439234e58d396b4e9023aa30eb193ac6ceb8c3ae9132664d9d937494ed853c6554911567655d2557715650d595b571515c645765166ca59d2569025a46969585b19330adcc4bb3266ccd833481cd4073712ced8750b3d446f5133d456f5173d4c1b5481d5a275716d5d4760add921766cadaa30b50135c4538425a10b3306d4a135711 ++
      wordBlock 18 54 0xd4178b6b12f2b0bcad36a70daa33aa6d39505b4ab612b2dcd8bda52f6b4d88336a2cdb4b36e30db9c3a460ea8b3aa70eb4b3b654eda53b6b0edad4c99137514f3a958d05664162645a46169405a50d6c6dcd20336b1cdbdb5676d5b5b5b4bd81776445d95236b4b2d204b4a92d6b4b7162ed84bba435c58d913⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : BetaIrreducible20Modes.m3250.check models[3]! input0=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input1 : Chunk := ⟨344,
      wordBlock 18 60 0x3640cda1936c6cdd94390b4e48d39334e6ca3ab30eb1b3ad30eb8c3ae70eba44c0b936364e509563655b45577155e4559435654d595b573515d9459b2969425a5616b5cccc033360cd20734a9cdc473b61d42cf511bd44cf515bd4a035286d52075689d640f601dd82b76485d9234b4292d404bba1358c4d7914f589674acc2bb3286d5c47674a ++
      wordBlock 18 59 0xd01e36a6cec254f395538458e1163a4d84acb7312f0b4d11b35858d6d636a2cdb9c3a40cea8b3b0b4eda23b6a8edac4cd8133644dbd937714de4539824ee85517354dd15b5c58d9169035a60969925b6ab3236ccadb3480cdadb36f6cdcc752c4d5a3b56d6d6a27602dd94036883daa2f6b4b2d400b5812d8d8b7112e884bb612f6a8d636⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : BetaIrreducible20Modes.m3250.check models[3]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input2 : Chunk := ⟨345,
      wordBlock 18 60 0x36e8cdd9439034e58d396b4e60a39b28e78a3a068e9023a86ceacc3ae30eb9c3ae9132664d8c936764dd2539424f0b556f155dc557915604d581b5610159035664d5d545982969025a5096b5c5b18b3712cdc5b374aced87511bd4bd35344d5b475712d5c5b6505d9b2b670ada408bba135e4538424f0a93c624f589674a5a10b3306d8477674a ++
      wordBlock 18 49 0x3505e2f0953035cc0d73440d5103570ad5c3b64402dbd8b7363446cd9833682cda233b0b4eda53b6b530764e6493da555959598358d916c6acc1bb3500cd4173676cdbdb3771d59cb5676d5b5b612dd8b10b42d2d414b5812d8c8b7912ed84bdaa340ccd7163644cd9933686cdb1b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : BetaIrreducible20Modes.m3250.check models[3]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input3 : Chunk := ⟨346,
      wordBlock 18 60 0x396b4e60a39e28e7923a830ea1b3ac6532664cd9936764dd393c224f0b53c644f6a95073549115632558d9567655d25575155dc558135606d59435664d5c545755162445982967495a10d69025b1933246cca033346ccd933481cd2a73501cda273711cdc4b374eced875073d42cf511bd456f5244d52076505d9a2769022d404e5053a8735711 ++
      wordBlock 18 48 0x36a6cea9bd416f5656d816cb7312f694bdad36a2cdb8b3ad2ced953b688edad4c1d939924f69569435a6696b4b5b6b73236cd20336b1cea875756d82af6480daa2f6b4b2d204b6362dc44b7122de48bb612f0a8bda2358c8d63635e48d9133664cda1c36c6cdba339434e58d⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : BetaIrreducible20Modes.m3250.check models[3]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input4 : Chunk := ⟨347,
      wordBlock 18 60 0x3a86ceacc3ad30eb5c3ae71302e4c99933664d8d936764dd3938404e5093c64540cd5244558d9567655b4556f155d25577155e4558135654d595b573515d945891166ca5a10d6942cc0bb30adcc99b3346ccd935073d456f5234d491356d1d5d275771d827760add923766cadaa30b5a92ee84d7913a8713d625610d674a5a56b3366d4a13674a ++
      wordBlock 18 55 0xda9ccd1173656d416f5440d52235656d80af68c2da830b60e2dbc4b6f235858da0c36a30db9c3a82ceda53b6b530764e6493da556d315b5c5b1b73480cd21734a8cd5073676cdbc75480d5d3b5756d81776445da870b5812d8d8b7922ed84bdaa358d8d6d136870dba137650e48d39614e58d396b4e6ca39e28ea0c⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : BetaIrreducible20Modes.m3250.check models[3]! input4=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input5 : Chunk := ⟨348,
      wordBlock 18 60 0x35e48d9033644cd9933686cdb1b37650e40d390b4e4cd39614e58d39828e70a39e28e9023a864ea1b4d8d938404e4093c224f1913c65549115274558d956d15606d59135664d5c5457651601d58911660a5a4096c2dcc0bb3481cd2a7368ecdc4b511bd44cf5244d520756d1d5c4b60add89136505d9c2b6a8c2d0a4d631558c5681acca1b611d ++
      wordBlock 18 55 0x131353b3b553a036a7130754cb993d1554e933135ce887509edac2cb6f62f694bdad35bd8d98336a30ea9c3b694edad4c98139924f695527056141598358991678a5a16169825a649699a5b1b73226cd20336b6cdbdb568ed5adb56d6d5ccb605dd84b4b4812d414b6362de48b9022e884bc2a2f688d611358d8d6d1⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : BetaIrreducible20Modes.m3250.check models[3]! input5=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input6 : Chunk := ⟨349,
      wordBlock 18 60 0x3a408e91a3a830ea1b4c0b932664cd9936364d9d9374e4e4093c2d4f5915033541cd5611559c9567655b45581b5654d595b5755166ca5a06d68405a409695b5b19332a6ccd933481cd2a73712cdc5b374ed40cf5073d456f5244d4c035374d520756b1d5b475716d827760add89136485d9b2b670ad9c48d6313a87138424f18958435a10b3306 ++
      wordBlock 18 59 0xeca534478d68e36a64daa13b2b53ce5cd103505b2da38b6f62dcd8baa12eb84bc2c2f0b4db6437050ea0b3ad2cec2d4c1d93364549c156d656d71626458d9169435ad2d6c6acc8db36b6cdbdb3736d447b5732d5d5b602dd94036b4b2d204b4a92d8d8b7162e884d611358d8d6d135bc4d71636870e42d39214e48d39334e50039b28e70a⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : BetaIrreducible20Modes.m3250.check models[3]! input6=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input7 : Chunk := ⟨0,
      wordBlock 18 60 0x876aa2b5c8b5924b8b25c48a5ad2a870aba3318c4c71231e491c2a47151295b4b0952c64518c5474e5256e128684bda1c2a873562a998aa862c258b29642369282c9656259d89a64299d8aa63319d91cad4b2b5468e532b61b1b8744a1d158ac6e4b0b92c6c96d626d70a6f132d2d16d649bc52da5536aa1b5c8b6964b4b936a8aa19318c91c2c ++
      wordBlock 18 15 0xa50d5214e12a625d58a48d29334ab5c31bc51daa4b39546f15244d49938499a1366⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : BetaIrreducible20Modes.m1792.check models[3]! input7=true := by
  apply ModeRow.check_shared (columns := Suffix31112.fits)
  all_goals decide +kernel

def input8 : Chunk := ⟨1,
      wordBlock 18 60 0x52341499084d9a13a088d9a2d6425858c5084a06d295b5256e223688bda2a1c90a0242b09282e4a1b251a09656259d8a440299d8aa64462612ca54b2b54cad88c02233090c0243309344894a825b589b5c31220c4a831320c6ca32d2d16d645c591918466411dac4a4612da551bca1dac889822da5909c24b4b25c58c5a8519ca1cac88bc0c672 ++
      wordBlock 18 8 0x2ae711c6a5214e1cea8aa30975629320ab64⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h8 : BetaIrreducible20Modes.m1792.check models[3]! input8=true := by
  apply ModeRow.check_shared (columns := Suffix31112.fits)
  all_goals decide +kernel

def input9 : Chunk := ⟨3,
      wordBlock 18 60 0x524421d92876aa2b5c8b5922da492d24a50031420c5a9318c516164b0954631518d947495256a123684a1a2c258b2b6423692a264cad933489440251a0967629100a676311a11cad4b295468951a394cad84c02230090cc24d1225b589b5c2ad64c6ca31d2918d0464411cd447651291851bc94daa86d721dac889c22b598ad849716498c622f0 ++
      wordBlock 18 18 0x25d4a1d628ae724b892ae70c791471891c6a51dc54850873a8a48d29334ab5c476491daa4b3952da4⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h9 : BetaIrreducible20Modes.m1792.check models[3]! input9=true := by
  apply ModeRow.check_shared (columns := Suffix31112.fits)
  all_goals decide +kernel

def input10 : Chunk := ⟨7,
      wordBlock 18 60 0x31c451c62521421cea8aa30a48d29320a54852341491352642126684d8213a0251a09656259d89a64299d8c468462612ca54b2b54cad86c6e233090cc24b0b92c6e4d12252a0ab6131220c4c831b28c6f232a2ccb4b45b591716466411d94476b1291851bca1dac88d8223a08ad662c65909c097162ac64c5a84656129584b1961cac88bc24a8b ++
      wordBlock 18 1 0xab9c⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h10 : BetaIrreducible20Modes.m1792.check models[3]! input10=true := by
  apply ModeRow.check_shared (columns := Suffix31112.fits)
  all_goals decide +kernel

def input11 : Chunk := ⟨8,
      wordBlock 18 60 0x84d821d92876aa2b5c8b6924370254a09616290b4c5a9318c4c7924b0954631518d9474951dca123684a1a22f48aa862c258b0b62cad908da4c2d4620118984a20128984b2954689532b61b1b88c02430090cc24b1b252a096d626d70a6f12ad64ab6131b28c6f231d2916d6464411d9449bc5291851bca1d94876b223608ad84aba1465624a8b ++
      wordBlock 18 20 0x25d491cea8ae724b892ae70c71131e451d6251dc61cea29234a4cd2ad70ab6432b251d92476a92ce54b6914913⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h11 : BetaIrreducible20Modes.m1792.check models[3]! input11=true := by
  apply ModeRow.check_shared (columns := Suffix31112.fits)
  all_goals decide +kernel

def input12 : Chunk := ⟨10,
      wordBlock 18 60 0x876aa437092e2c9792296b4a7312ae8cc52831cc8ca0b465411c2a471b12c2551d39481b5210e128088a8222b08a86e2a1c8aa66423690ac09656259d89a64299d8aa632a990c67649ac5288051a2548805220e1b1b8744a1d1588cc2430092c2e4b1b934a894a826d70c5484644129184b69623608ad862da592d2cab19465611c2c4a5624a8b ++
      wordBlock 18 15 0x9ba329434c50531c45485384a80975629220ab64476a949135264e126684d9a1d92⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h12 : BetaIrreducible20Modes.m1792.check models[3]! input12=true := by
  apply ModeRow.check_shared (columns := Suffix31112.fits)
  all_goals decide +kernel

def input13 : Chunk := ⟨14,
      wordBlock 18 60 0xa923517564b591474e66649a07668275a19d686b5aa646aa65aaa16ae8dc99372a26911ba71529c64a73569d15a81cea11ba9336c076b046ec12bb1326c4cdb34491cad4b2952cad51a25468e643d9aac9703d5cac9a856ec17345b5926f14b6954daa640b9915e66871a01d68475c033a40baa035ab696c033b06ad90ae701cea0f5a8476915e ++
      wordBlock 18 11 0x29c22474491daa4b39549035244d9912705cdc913a764a9daa⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h13 : BetaIrreducible20Modes.m1792.check models[3]! input13=true := by
  apply ModeRow.check_shared (columns := Suffix31112.fits)
  all_goals decide +kernel

def input14 : Chunk := ⟨15,
      wordBlock 18 60 0x52641aa1c705cdc910a86751756498d92d64518d9a0b56a9929cd2a9322a500b33a918984a20128984b2b54880532b590ee643d9a0f67234a9d64a856ea15eb05cd16d645c591918466411dac4a4612da564079902e64479915e66441a918700adc03372d2e901ea40ba94a8a56a29caca7652ada5b00aec033b1222c5a84b1959990701cec4c8 ++
      wordBlock 18 3 0x1aa0ca71894910⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h14 : BetaIrreducible20Modes.m1792.check models[3]! input14=true := by
  apply ModeRow.check_shared (columns := Suffix31112.fits)
  all_goals decide +kernel

def input15 : Chunk := ⟨16,
      wordBlock 18 60 0x4b3959950705cd1950518c547496ae91c07572101c990a9336a501b04cec4c9b1336c52851a254883643d9c0f672b26915ba9522a549b056ec17345b591910464611990476511dac49bc52da564079902e66441991868075a9186a561ab19a407a902ea52a295a8a72b29d94a8076a035ab696c5a8465612c65642b99990681d5c0ab72a2ec548⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h15 : BetaIrreducible20Modes.m1792.check models[3]! input15=true := by
  apply ModeRow.check_shared (columns := Suffix31112.fits)
  all_goals decide +kernel

def input16 : Chunk := ⟨17,
      wordBlock 18 60 0x724429daaa9236ada4b16a52d64518c5984066649a09d6a161c07672101c99272a269076a734aa076a9336a500ab396c528472b526b14b2952cad51a394cad643b9cac9a9526c54945c5918d0464411918473511d94476b126f14a461901e640b9911e664419b5c68075a0356a461ab61a407a902ea42ba9daca8076cdaa519c9474aa83d6c4c8 ++
      wordBlock 18 9 0x1c85072e269d62476491daa4b3952da4523414910⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h16 : BetaIrreducible20Modes.m1792.check models[3]! input16=true := by
  apply ModeRow.check_shared (columns := Suffix31112.fits)
  all_goals decide +kernel

theorem span3250 : BetaIrreducible20Modes.m3250.Ranked models[3]! BetaPrefixes.p331 129 136 :=
  (((ModeRow.Ranked.leaf (j:=129) (ids:=BetaPrefixes.p331) input0 (by decide +kernel) h0).append ((ModeRow.Ranked.leaf (j:=130) (ids:=BetaPrefixes.p331) input1 (by decide +kernel) h1).append (ModeRow.Ranked.leaf (j:=131) (ids:=BetaPrefixes.p331) input2 (by decide +kernel) h2))).append (((ModeRow.Ranked.leaf (j:=132) (ids:=BetaPrefixes.p331) input3 (by decide +kernel) h3).append (ModeRow.Ranked.leaf (j:=133) (ids:=BetaPrefixes.p331) input4 (by decide +kernel) h4)).append ((ModeRow.Ranked.leaf (j:=134) (ids:=BetaPrefixes.p331) input5 (by decide +kernel) h5).append (ModeRow.Ranked.leaf (j:=135) (ids:=BetaPrefixes.p331) input6 (by decide +kernel) h6))))

theorem span1792 : BetaIrreducible20Modes.m1792.Ranked models[3]! BetaPrefixes.p331 0 10 :=
  ((((ModeRow.Ranked.leaf (j:=0) (ids:=BetaPrefixes.p331) input7 (by decide +kernel) h7).append (ModeRow.Ranked.leaf (j:=1) (ids:=BetaPrefixes.p331) input8 (by decide +kernel) h8)).append ((ModeRow.Ranked.leaf (j:=2) (ids:=BetaPrefixes.p331) input9 (by decide +kernel) h9).append ((ModeRow.Ranked.leaf (j:=3) (ids:=BetaPrefixes.p331) input10 (by decide +kernel) h10).append (ModeRow.Ranked.leaf (j:=4) (ids:=BetaPrefixes.p331) input11 (by decide +kernel) h11)))).append (((ModeRow.Ranked.leaf (j:=5) (ids:=BetaPrefixes.p331) input12 (by decide +kernel) h12).append (ModeRow.Ranked.leaf (j:=6) (ids:=BetaPrefixes.p331) input13 (by decide +kernel) h13)).append ((ModeRow.Ranked.leaf (j:=7) (ids:=BetaPrefixes.p331) input14 (by decide +kernel) h14).append ((ModeRow.Ranked.leaf (j:=8) (ids:=BetaPrefixes.p331) input15 (by decide +kernel) h15).append (ModeRow.Ranked.leaf (j:=9) (ids:=BetaPrefixes.p331) input16 (by decide +kernel) h16)))))


end Seven.GateBits.BetaIrreducible20Rows20
