module

public import Draft.Core.GateRowsData.Suffix311111
public import Draft.Core.GateRowsData.Suffix31112
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.BetaIrreducible9Modes
public import Draft.Core.GateRowsData.BetaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.BetaIrreducible9Rows21

def input0 : Chunk := ⟨349,
      wordBlock 18 60 0x358d8d71035c48da1b36c6cdba4396b4e68d39b28e70a39e34e7953a408e91a3a86ceb4c3ae70eba44c0b932664d8d936764dd2539024e9995074549115636559c1567655d2558405611962445983566ca5a40b3246cc99b3481cdc4b5074d43c7511bd45735481d5c435712d8077609dd82b7611bd8c036485d9c4b6b4c4e11b30a9d4c0f6302 ++
      wordBlock 18 50 0x561796343cdac35446d84acb6892dbd8ba0e2eb98d61635a24d6d63682cdb6436e30e6893ad2d399254571534454d9156d6566495b4c59e3567955a16168c25a609699a5ad2f30b1cc5c73236ccb9b3446cd50736b1cdbdb5670d5b5b6b4b2d204b4a92d8d8b7122de48b9022e898bba4⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : BetaIrreducible9Modes.m3252.check models[3]! input0=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input1 : Chunk := ⟨0,
      wordBlock 18 60 0x86d921d92876aa2b5c8ad90942d25e549ba4296b4aa1b2ac6cc42d32c6d181b470b527494a06d2d63518d546765256e12f6872b622368b2b6423690bda4cd2933a89446251b89676269789a6426998a6762a990aa6649a25268d49ad528854a275468951a354cad86c6e1d128744e43039344e4d2a26d70cb4b45b5926f18b694942e4a0764233 ++
      wordBlock 18 16 0x31dc51cea8ae70ab9c51dc4a68d29b24ab6431b24c6f1476491daa51b254d135364a1a66⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : BetaIrreducible9Modes.m1794.check models[3]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix31112.fits)
  all_goals decide +kernel

def input2 : Chunk := ⟨1,
      wordBlock 18 60 0x8ad722d6490dcca5ad298d8aba4316b4c71031e28ca0b32c6d1c604b0952d6484bda228588bd89440259589a5e26998aa642a998c440311a1189849a212880532b61b1b88cc22b1b90c0e433392c2e4d10934a096d626d70c6ca31bc8cb4b4635919184765129184b69546f2876b22da592d2c9710499c14670872a22235932a0c670472a14688 ++
      wordBlock 18 5 0x213a28ae70ab9c32d6d1992⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : BetaIrreducible9Modes.m1794.check models[3]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix31112.fits)
  all_goals decide +kernel

def input3 : Chunk := ⟨3,
      wordBlock 18 60 0x296b4aba431c40cb8a4617928404b59147495210212f688a8222b08aa662ce1908da4a8992b264ca925118946e25958aa6446201189849a3526b54b285468d5220213008744a230088cc2430090c0a433092c6a4d1225b589b5c29bc4ab592ad84c6f2463591910476b126f14a46146ca51bc94daa86d721d948ad664daa250b94670299c0c670 ++
      wordBlock 18 17 0x11cea8ae70ab9c873a8a68d32b24cb49476491daa51bc549108499a1d928ad722d648b690a42d⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : BetaIrreducible9Modes.m1794.check models[3]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix31112.fits)
  all_goals decide +kernel

def input4 : Chunk := ⟨7,
      wordBlock 18 60 0x25e48a5ad316b4c7303282d195b471811c644b591495b84bda22f68aa262a988ab862c2592b264cad25100946c259589a5826980a676311a1189849a2128804a2652ca586c6e233090c02433292c2e4b1b934424d282ad64c6ca32d2d18d6476511dac4b69546ca51bca1d948ad862da592d2c97102ac612670519c21ca8932a0c670472a22b18 ++
      wordBlock 18 7 0xa54c5234613a284b98cac94664a2d64⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : BetaIrreducible9Modes.m1794.check models[3]! input4=true := by
  apply ModeRow.check_shared (columns := Suffix31112.fits)
  all_goals decide +kernel

def input5 : Chunk := ⟨8,
      wordBlock 18 60 0x51bc54913869822d648b690979229400a5ad2ae90c5033282ccb8a4585928404b5914636519d9495b8734a2a888aa822ce19286c9446259589a6026990a674299d9188049a352ca14b2a546898744a4b0b92c6e4d2a252a096d62ad64c6f232d2d16d6476511dac51b2946f2536aa1b5c876521dac8ad664b4b936a8ab18498d64a882a9822b18 ++
      wordBlock 18 12 0x31dc51cea873aa4cd125bd8ab5c31bc4cac945bd91d92476a946c9⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : BetaIrreducible9Modes.m1794.check models[3]! input5=true := by
  apply ModeRow.check_shared (columns := Suffix31112.fits)
  all_goals decide +kernel

def input6 : Chunk := ⟨10,
      wordBlock 18 60 0x4b6b54d135364a1a6686d921d92876aa2b648b6b64276250ac9b9c26e90a5002a879181b46141195b470ad281b5206d495b84bda22f68aa222ac98b0962c2d8b2b6423692b264cd2269789a6629100c4404620128854b2954cad8744a1d1390c0e433392c224b1b934ac94a82ad84ca8832d2d2da58ad662b618b694ab18310ae423392a222b18 ++
      wordBlock 18 12 0x26b991cea5234548509304caa882ad90cac9473491d92476a9299d⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : BetaIrreducible9Modes.m1794.check models[3]! input6=true := by
  apply ModeRow.check_shared (columns := Suffix31112.fits)
  all_goals decide +kernel

def input7 : Chunk := ⟨14,
      wordBlock 18 60 0x669919a66681d1a0ad686b5a8856a675aa64701d9c0a9702b5c992a446a911ba511a946ea734a9d13a81d2a076a846ec11bb1326c4ceb344acd2b472b5268949a3526b54a2152ca54b2b5468951a3590ee643d9c0ea703c6a15ca85c6c17345b592da5640b99a1e66d71a81d700cdcb4ba407a91aca50baa01da80d6ada5b00cd91acb03c9a0f1 ++
      wordBlock 18 16 0x498354c13474491d92476a949035344d9b646ad91c913a764a9daaa9235467651d25495b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : BetaIrreducible9Modes.m1794.check models[3]! input7=true := by
  apply ModeRow.check_shared (columns := Suffix31112.fits)
  all_goals decide +kernel

def input8 : Chunk := ⟨15,
      wordBlock 18 60 0xa80ceadadb36b51c60499d92c2566649aa646a999aba4a7182a074a81daa0f6a9102c076b04aec133b1102c500b1422cd104626126884b2954cad643b990f67234a9d64a8572ad64b05cd18d6464611d10476511dac4a4612da5640b99910664619a1e6a461c02b700cdcb4ba407a902ea76529dacab696c033b12214670472a14688532a198d6 ++
      wordBlock 18 6 0x72142cc50524094d1072442a01e⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h8 : BetaIrreducible9Modes.m1794.check models[3]! input8=true := by
  apply ModeRow.check_shared (columns := Suffix31112.fits)
  all_goals decide +kernel

def input9 : Chunk := ⟨16,
      wordBlock 18 60 0x7244d1c6051d259a60686b5aa88701d9c0ad706b5c840a41da9c60a71b2a076a9402c0f1b1326c4ceb140ecd1046261268d51a25468d643b990f66ab25c0f1703d9cac9a85c6a549ab59116d6464611d10476511dac4a4612da564079902e664419b1868075a0356ac62901ea50ba9ca8a7652a01da80d6ada54a5652c606a9811ca8532a2c54b ++
      wordBlock 18 2 0x5204d4d10⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h9 : BetaIrreducible9Modes.m1794.check models[3]! input9=true := by
  apply ModeRow.check_shared (columns := Suffix31112.fits)
  all_goals decide +kernel

def input10 : Chunk := ⟨17,
      wordBlock 18 60 0x724429d924b591463651d259992686b5a8806a991aba4702b5c88072a25cb8aa41da946ea734aa076b03c6c4c9b133accd2b33aacd1246261268d4b285468d532a590ee6ab85c0f172349cac9a7592ad64b152518d6464411918476b12918640b9981e66441991866d71a01d680d5a918a407a942ea7652a01da80d6cdaa499c2a0f172b2aa159 ++
      wordBlock 18 5 0x11d92476a9490252441c900⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h10 : BetaIrreducible9Modes.m1794.check models[3]! input10=true := by
  apply ModeRow.check_shared (columns := Suffix31112.fits)
  all_goals decide +kernel

def input11 : Chunk := ⟨18,
      wordBlock 18 60 0xa764a9daaab6b518164656d281b661599992666559a60682d5aa886aa61c0ad7264a9cd2a744ea500b04cec503b142ecd12462611cad49a2126b04a2152ca54b2b546b052201aac972b26a549b05cd18d64644119184a4612da551b299b18680d5a81d6ac61c033a52a2a01da80d6ada5b00cd181e499c12959519c1aa6072a22c0f26635ac54b ++
      wordBlock 18 5 0x291335304d90ea476a94d13⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h11 : BetaIrreducible9Modes.m1794.check models[3]! input11=true := by
  apply ModeRow.check_shared (columns := Suffix31112.fits)
  all_goals decide +kernel

def input12 : Chunk := ⟨19,
      wordBlock 18 60 0x4a06d2d6451d259a666aa21aaa06ae929468a71529cd2a81d2a076ab192c076b04cec4c9b140ec508b142ec52bb344928814a2652ca14b2a54689643b990f6683d9aac972b26a15cab592c173464411918476b1291851bc94daa640b99910668799b1866d71ab186ad65c02b700cdcb4ba407a902ea76529dacb36a929594b585aa6072a22c54b ++
      wordBlock 18 8 0x49d314813473491d92476a9c173a764aa488⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h12 : BetaIrreducible9Modes.m1794.check models[3]! input12=true := by
  apply ModeRow.check_shared (columns := Suffix31112.fits)
  all_goals decide +kernel

def input13 : Chunk := ⟨20,
      wordBlock 18 60 0x499d12d6451d2591aa666499a64682d5a1ad6a215a99d6ae91c0ad7264a9440a71529c60a734a9d13a9102a500ab386c132b04cec440b1402c508b344d26894a275468966349cac9a456e9d64a856ead64b05cd1d10476511dac49bc52da551b294daa680d5a81d700ce9ca8a76b2a01da80d6c033b1222cc2bb36a92c60a74411ca8532a1c0f2 ++
      wordBlock 18 13 0x19982a44cd4c13a95311daa66449991b705cdc9137246dcb49a92351c60⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h13 : BetaIrreducible9Modes.m1794.check models[3]! input13=true := by
  apply ModeRow.check_shared (columns := Suffix31112.fits)
  all_goals decide +kernel

def input14 : Chunk := ⟨21,
      wordBlock 18 60 0xab0b6adadb32b6cdad4656d1c60471b126764a0792c254b0b5481b531a1999266981aa886aa25aaa17264a9c54a71829c64a9326a500b1422c50bb31a2cd1046261268849ac128984b2954cad6ab25cac9a952518d6464611d10476511dac4a4612da551bc9981e664419b186ac629ca8a7652ada5b10ad181e519c1aa60472a146886635ac54b ++
      wordBlock 18 9 0x14813b13a6cc5072346a54c66d6dc9137286dcb5b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h14 : BetaIrreducible9Modes.m1794.check models[3]! input14=true := by
  apply ModeRow.check_shared (columns := Suffix31112.fits)
  all_goals decide +kernel

def input15 : Chunk := ⟨22,
      wordBlock 18 60 0x5244dc913a76492d64518d9474966981a1ad6ae91c0ad72e2a9076a51ba9cd2a81dac076b03c6c4c9b140ec52bb33a9188046261268d4a201468951a354ca9643b9aae1703c5c0f672b269d64ab59116d6464411918476511dac4a46146ca64079902e664419b1866d71a01d6ac62942ea7652a01da80d6c488b12a2cdaa4a565aa60a83c6c54b ++
      wordBlock 18 3 0x14813476491daa⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h15 : BetaIrreducible9Modes.m1794.check models[3]! input15=true := by
  apply ModeRow.check_shared (columns := Suffix31112.fits)
  all_goals decide +kernel

def input16 : Chunk := ⟨23,
      wordBlock 18 60 0x7244dcb49a764a9daa518d94749682d5a1ad6a101aa646ae91c0ad72e2a9cd2a744ec133b344acd13472b526884a2612ca14b2952cad6ab25cac9a7592ad64b05cd18d6464411918476511dac49bc529184b69546ca66441991866d71a0356a075a9186ad65c033a76529daca8076a035ab696c033b30aecdaa460792d61519c2c0f251a2198d6 ++
      wordBlock 18 9 0x291335304e9cea643a91d92476a9490366059a900⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h16 : BetaIrreducible9Modes.m1794.check models[3]! input16=true := by
  apply ModeRow.check_shared (columns := Suffix31112.fits)
  all_goals decide +kernel

def input17 : Chunk := ⟨24,
      wordBlock 18 60 0xa9221185066141999266999a1ad6aa21c0ada41ba9076a51029cd2a81d2a076a9402c076b046ec503b142ecd12b344ecd2b4620128994b2952cad522014cad643b990f666349a0f66ab85c0ea7234aa549b05cd19104a4612da5640b99910668799b1866d71a81d6ac61c033a407a902ea52a2a01da80d6ada5b00cec488646b1aa6072a22c54b ++
      wordBlock 18 8 0x5304d4d53723451daa66d91c173a764a9daa⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h17 : BetaIrreducible9Modes.m1794.check models[3]! input17=true := by
  apply ModeRow.check_shared (columns := Suffix31112.fits)
  all_goals decide +kernel

def input18 : Chunk := ⟨25,
      wordBlock 18 60 0xa764aadad471411c6049d252c2551d259a66681d1aa646ae91ca8972e2a911ba51029500a71529cd2a81daa440a9402c11bb1402cd1049a252ca551a254cad643b990f6683d9aac9703d9cac9a7592a15cab592c173474411d94476b12da551b299a1e66d71ab59700adc03372d2e901ea40ba9ca8a7652c02bb00cec488b32a2cdaa472a14ca8 ++
      wordBlock 18 11 0x2cd51a9035274c6ae72a50847649470a6ad71c133705cdcb5b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h18 : BetaIrreducible9Modes.m1794.check models[3]! input18=true := by
  apply ModeRow.check_shared (columns := Suffix31112.fits)
  all_goals decide +kernel

def input19 : Chunk := ⟨26,
      wordBlock 18 60 0x51d25495b66649a1ad6a215a89d6a675c0ada41da911ba511a9c50a71829cd2a744ea076a9402c11bb1102c4c9b1422cd2b49a35468951a3590ee643d9c0ea703c5c8d2a456e9d54a85c6a549ab592c173b152516d6474411d94476b12da564079902e6a075c033a407a942ea72a29daca8076ada5b00cec488b32a2cdaa4b1811ca8532a1a0f1 ++
      wordBlock 18 8 0x498354c13a953199127244eaca5471812d64⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h19 : BetaIrreducible9Modes.m1794.check models[3]! input19=true := by
  apply ModeRow.check_shared (columns := Suffix31112.fits)
  all_goals decide +kernel

def input20 : Chunk := ⟨27,
      wordBlock 18 60 0x72c2ea19db12a5285851d259992682b5a1ad6a991aa666ae91c0ad706b5c992a41b2911ba511a946ea53baa074a81daa4c9b01dac11bb04cec4c946261268d4a201468d643b990f6703c5c8d2a8572a171a9526c173b152518d64644119184a46146ca640b99910668799b5c68075c02b700ce901ea50baa01da80d52670646b2a0f151a2198d6 ++
      wordBlock 18 8 0x66899260d46649490252441ab6472401c910⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h20 : BetaIrreducible9Modes.m1794.check models[3]! input20=true := by
  apply ModeRow.check_shared (columns := Suffix31112.fits)
  all_goals decide +kernel

def input21 : Chunk := ⟨42,
      wordBlock 18 60 0xb32b413a4053b818d206648236408e9025ad0a56c299d10bd844ce1152445ad1256c499284bda1c2d872b61cd28b0962ca58b2b64ace933aa905ea41b2911aa511a9cd2a744a9d13a81d2a076a846ec076b03c6c4c9b344ecd2b0606c181d088ce1b1b8744e433392c2ea15ca85c6a549b05ce1b5c8b6964b4ba8076ada5908cc142e0a0744233 ++
      wordBlock 18 12 0x1204c126611224448d112a61a66876aa2b5c8ad92a0b5a9236c4a9⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h21 : BetaIrreducible9Modes.m1794.check models[3]! input21=true := by
  apply ModeRow.check_shared (columns := Suffix31112.fits)
  all_goals decide +kernel

def input22 : Chunk := ⟨43,
      wordBlock 18 60 0xb36b4199208d8c236410dcc499288bda2a1b932b6905ea51029c50a7192a076a83dac133b1102c508b31a2cd10060582225088cc4236110b61b1b88c02433392c2e4d10a8572ad64b056ec173052a019180898022700a4604270112221dac8b1822da5909c24b4ba40ba9ca8a76529dacab696c488b32a018d608e961a1e888d64233a74421d10 ++
      wordBlock 18 9 0x22b9c86b9aa5080489814680a2621c5087182a48d⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h22 : BetaIrreducible9Modes.m1794.check models[3]! input22=true := by
  apply ModeRow.check_shared (columns := Suffix31112.fits)
  all_goals decide +kernel

def input23 : Chunk := ⟨44,
      wordBlock 18 60 0x871421c60a8676a48d053b8195b08d9045ad1256e1280870b62a888b2824cada417a9076a511a94eea71429c54a71829c64b140ec52bb3440181b0a06c42351102e4b0b92c6e4d10a7592ad64052a02260109c04488112a21dac8ad862da5909c2901ea50ba9ca8a8076ada5b10aec488b32a029591152e2235a7440142e874422b18a8566c54b ++
      wordBlock 18 3 0x481304980146e⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h23 : BetaIrreducible9Modes.m1794.check models[3]! input23=true := by
  apply ModeRow.check_shared (columns := Suffix31112.fits)
  all_goals decide +kernel

def input24 : Chunk := ⟨45,
      wordBlock 18 60 0xab692c4ad0664825ad1132445491264a128084bda1cd288a0222b088bda2ac98b2864a8992b26905ea511a946ea71529c64a734a9d12a81dac0f1b133accd2b3448142d088d8281e108d8442d88cc2430090cc24b0a92c6a9d64b15241910064602260089c02918109c21b5c876521dac889824270936aa901ea7652a01db36a818d6050baa159 ++
      wordBlock 18 10 0x6158248d0a2621266876aa2d648b692a19da9236a4ad⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h24 : BetaIrreducible9Modes.m1794.check models[3]! input24=true := by
  apply ModeRow.check_shared (columns := Suffix31112.fits)
  all_goals decide +kernel

def input25 : Chunk := ⟨46,
      wordBlock 18 60 0x876aa9daaa922019920a67449928686e1c2d8734a2a888aa662aa18b2964cada54a29cd2a744a9d13a9402c440b33aacd2b050ac18160607422361102e1d1388c02233090cca4b0892c2e4b1b9344e4d2aa456ea549b056ec173052a02260089c042701122044a8889c22da5909c294a8a8076ada5b1222c4a806358454b06078281d8ac62c54b ++
      wordBlock 18 7 0x4813051a01846061582276092221266⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h25 : BetaIrreducible9Modes.m1794.check models[3]! input25=true := by
  apply ModeRow.check_shared (columns := Suffix31112.fits)
  all_goals decide +kernel

def input26 : Chunk := ⟨47,
      wordBlock 18 60 0xa2621a668764a1daa9364a9d92a9202ada4b3648236408e921cd28a87a2a888aa662ca18b3864ac9a417a90f6a744aa074a81daa0f6a9102ac64b01dac468b142ecd12050ac181b088d8423686c6e430390cce4b1ba7592a15ca9526ad64b056ec173052a019100a4604488112a21b5c876b2902ea52a2c4880a564454b92b284233110ae2b18 ++
      wordBlock 18 9 0x12e6a942012261204c1266051a01850089982858⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h26 : BetaIrreducible9Modes.m1794.check models[3]! input26=true := by
  apply ModeRow.check_shared (columns := Suffix31112.fits)
  all_goals decide +kernel

def input27 : Chunk := ⟨48,
      wordBlock 18 60 0x6348195b0664823640a674495b1264a1280870b61cd28aa662ac98b2864ac9932b69440a51129c60a734aace1b04cec508b31a2ccd2b344c142d0a06c42358744e230088cc24b0a9344e4d2ba456e9d64a856ead64b05cc14a8089c04270112221d94889c22c608b6964270a72a29dacab696c033b30ac15ac92b2a4c2ba744022350a0761d10 ++
      wordBlock 18 10 0x1204ecd53051a21c60876aa2b5c92d269daaa9236aca5⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h27 : BetaIrreducible9Modes.m1794.check models[3]! input27=true := by
  apply ModeRow.check_shared (columns := Suffix31112.fits)
  all_goals decide +kernel

def input28 : Chunk := ⟨49,
      wordBlock 18 60 0xa953014680a2621c5087182a48d0656c199208d9045ad1256c4992870b62a889286e4cada51129c50a71529c64a9326c52bb31a2cd100889442361102e1b1b92c2e4b1b934429d64a9526ad64052a02270109c04488112a21dac8ad862c608b6964270a72a29dacab696c488b32a018d60a564454b888d642f2a7440181e088d61d108ac62c54b ++
      wordBlock 18 5 0x213a284b9aa508048984813⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h28 : BetaIrreducible9Modes.m1794.check models[3]! input28=true := by
  apply ModeRow.check_shared (columns := Suffix31112.fits)
  all_goals decide +kernel

def input29 : Chunk := ⟨50,
      wordBlock 18 60 0x869821d928b5922da49364a9d92a8676a485a9236ada4b3648195b11338495b8aa222a898b2862ce19286e4ac9932a69076a43da9446a71529c6ca734a9d12a81daa440a9402ac64b03dac440b142c181b0a06c440b92c6e4d12a759014a81122044a886d721d94876b22d61a50ba94a8a8076a035b122029591152e4aca050b8442b8ac62a159 ++
      wordBlock 18 10 0x123464cd11204ec171051b8185006200248d0a1604903⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h29 : BetaIrreducible9Modes.m1794.check models[3]! input29=true := by
  apply ModeRow.check_shared (columns := Suffix31112.fits)
  all_goals decide +kernel

theorem span3252 : BetaIrreducible9Modes.m3252.Ranked models[3]! BetaPrefixes.p331 135 136 :=
  (ModeRow.Ranked.leaf (j:=135) (ids:=BetaPrefixes.p331) input0 (by decide +kernel) h0)

theorem span1794 : BetaIrreducible9Modes.m1794.Ranked models[3]! BetaPrefixes.p331 0 29 :=
  (((((ModeRow.Ranked.leaf (j:=0) (ids:=BetaPrefixes.p331) input1 (by decide +kernel) h1).append ((ModeRow.Ranked.leaf (j:=1) (ids:=BetaPrefixes.p331) input2 (by decide +kernel) h2).append (ModeRow.Ranked.leaf (j:=2) (ids:=BetaPrefixes.p331) input3 (by decide +kernel) h3))).append (((ModeRow.Ranked.leaf (j:=3) (ids:=BetaPrefixes.p331) input4 (by decide +kernel) h4).append (ModeRow.Ranked.leaf (j:=4) (ids:=BetaPrefixes.p331) input5 (by decide +kernel) h5)).append ((ModeRow.Ranked.leaf (j:=5) (ids:=BetaPrefixes.p331) input6 (by decide +kernel) h6).append (ModeRow.Ranked.leaf (j:=6) (ids:=BetaPrefixes.p331) input7 (by decide +kernel) h7)))).append (((ModeRow.Ranked.leaf (j:=7) (ids:=BetaPrefixes.p331) input8 (by decide +kernel) h8).append ((ModeRow.Ranked.leaf (j:=8) (ids:=BetaPrefixes.p331) input9 (by decide +kernel) h9).append (ModeRow.Ranked.leaf (j:=9) (ids:=BetaPrefixes.p331) input10 (by decide +kernel) h10))).append (((ModeRow.Ranked.leaf (j:=10) (ids:=BetaPrefixes.p331) input11 (by decide +kernel) h11).append (ModeRow.Ranked.leaf (j:=11) (ids:=BetaPrefixes.p331) input12 (by decide +kernel) h12)).append ((ModeRow.Ranked.leaf (j:=12) (ids:=BetaPrefixes.p331) input13 (by decide +kernel) h13).append (ModeRow.Ranked.leaf (j:=13) (ids:=BetaPrefixes.p331) input14 (by decide +kernel) h14))))).append ((((ModeRow.Ranked.leaf (j:=14) (ids:=BetaPrefixes.p331) input15 (by decide +kernel) h15).append ((ModeRow.Ranked.leaf (j:=15) (ids:=BetaPrefixes.p331) input16 (by decide +kernel) h16).append (ModeRow.Ranked.leaf (j:=16) (ids:=BetaPrefixes.p331) input17 (by decide +kernel) h17))).append (((ModeRow.Ranked.leaf (j:=17) (ids:=BetaPrefixes.p331) input18 (by decide +kernel) h18).append (ModeRow.Ranked.leaf (j:=18) (ids:=BetaPrefixes.p331) input19 (by decide +kernel) h19)).append ((ModeRow.Ranked.leaf (j:=19) (ids:=BetaPrefixes.p331) input20 (by decide +kernel) h20).append (ModeRow.Ranked.leaf (j:=20) (ids:=BetaPrefixes.p331) input21 (by decide +kernel) h21)))).append ((((ModeRow.Ranked.leaf (j:=21) (ids:=BetaPrefixes.p331) input22 (by decide +kernel) h22).append (ModeRow.Ranked.leaf (j:=22) (ids:=BetaPrefixes.p331) input23 (by decide +kernel) h23)).append ((ModeRow.Ranked.leaf (j:=23) (ids:=BetaPrefixes.p331) input24 (by decide +kernel) h24).append (ModeRow.Ranked.leaf (j:=24) (ids:=BetaPrefixes.p331) input25 (by decide +kernel) h25))).append (((ModeRow.Ranked.leaf (j:=25) (ids:=BetaPrefixes.p331) input26 (by decide +kernel) h26).append (ModeRow.Ranked.leaf (j:=26) (ids:=BetaPrefixes.p331) input27 (by decide +kernel) h27)).append ((ModeRow.Ranked.leaf (j:=27) (ids:=BetaPrefixes.p331) input28 (by decide +kernel) h28).append (ModeRow.Ranked.leaf (j:=28) (ids:=BetaPrefixes.p331) input29 (by decide +kernel) h29))))))


end Seven.GateBits.BetaIrreducible9Rows21
