module

public import Draft.Core.GateRowsData.Suffix21212
public import Draft.Core.GateRowsData.Suffix32111
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.BetaIrreducible6Modes
public import Draft.Core.GateRowsData.BetaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.BetaIrreducible6Rows14

def input0 : Chunk := ⟨321,
      wordBlock 18 60 0x18c025a1ed491834ce0e11839020e64853031552456d118c0863a218e9065ad1ad3230a98ce8a34a98e99a524495b465a1b98912668d99b2b3712cdd275159d5b4433030ed8c64461a11868d68c8ce3b63940d65485958d7302bd5217563514bd858d28ca02528098a033364d4a035300d5c436300d8c0f67490ce8b33020cd8c64ce9ab3b3303 ++
      wordBlock 18 8 0xd607a6ba4980bb30330e200390014c005910⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : BetaIrreducible6Modes.m3324.check models[3]! input0=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input1 : Chunk := ⟨336,
      wordBlock 18 60 0x3686cdb1b36e90dd13396b4e68d3ad30eba44d9d937494e4093daa541d1527455b45595b5857162445a4096b4c5b0b73266cd2075159d45735244d52075689d5d276485dad30b9032f0acd995390b8e6ce3ab393363540d5581d56655601e5891966ced40d75485d5a34b42d2ee9330adccd93611bd8567668935e54ea1e4f0ad3d63ccc0f3363 ++
      wordBlock 18 15 0xec2b3b6a96daaccbdb3446cdbd930335899b6446dab396c2bcd214b6362e408bda2⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : BetaIrreducible6Modes.m3324.check models[3]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input2 : Chunk := ⟨337,
      wordBlock 18 60 0x560795992cd2033485cdc4356762d8d8b7922e408da1b36e90e5ac39e48eba44c9993902549d162445a4096b4c5b0b56c64cc0bb3712d41d3515bd9237654cd9b28bb6337654eace4c0ad336359b3b5235d521766ce2d0b4b5002d6b0d63635c40e5004e1013c604f19156765610158465a1033280cca175300d5c436300d8c0f66883a87b5285 ++
      wordBlock 18 8 0x2f2a0edac3b6b764442f694da1e39a213da5⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : BetaIrreducible6Modes.m3324.check models[3]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input3 : Chunk := ⟨338,
      wordBlock 18 60 0xcd2173500d94036503dad2cb63635b44da1b37650e7954d8d9374955d2559595759162445b0b56c64cd20750f1d45675274d540f5689d5d27624435214e42e39b3939034ed8d503555e55601e59b3b3b63d5217568dd8078b50035400d6363a86d38404f1915676561016840cca033285d4c036280d9a276749cc2a7668d2d0acb50335e575285 ++
      wordBlock 18 12 0x4ce94ba893b6b0bda52f6b0ea883aa2532604cd915d105a4016b4b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : BetaIrreducible6Modes.m3324.check models[3]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input4 : Chunk := ⟨339,
      wordBlock 18 60 0x4ce8b3676cdbcb644639a2136355607b3485d4918b4812d2a4b6362e408bb6136e90e7943ae88eba44c99936364e4093da259b296902cd2073712d45675481d59d36485d9c48e01e390b8e6ce540d55795d40d75485d5a34bba435c41384056101584659d256840cc2b73280ccc035300d4c0b6300d9a24bba24f585674cd9d30d7955a0796846 ++
      wordBlock 18 2 0x2f2a4edac⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : BetaIrreducible6Modes.m3324.check models[3]! input4=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input5 : Chunk := ⟨340,
      wordBlock 18 60 0xcd4033885d491b6503dad2cb6362ed84bda235204da1b39e48e9024e4093b614f68958d159b2969025b0b734a9cdc4b3b61d5204bc2b36654dd95540d5581d566555d9559b3b3503ced8f5035d9b38b500358d8d71235e48e5003940cea1b3ac60eb1b4e10156765610168405a565695bcca035280d5c435712d8a036300d9a20b42b2d40d6846 ++
      wordBlock 18 7 0xec2b3b65533a22c0cf501d3aa20ea89⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : BetaIrreducible6Modes.m3324.check models[3]! input5=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input6 : Chunk := ⟨341,
      wordBlock 18 60 0x564416900cd4035246d54036500d940f6a882c0b8d6d13686cdba44f6893daa55d2559595656d5cd1575855d9459b2b302ecc91b3481cd2a73712d48cf5244d4d935481d59d356d1d5d276244d9b2b6b4c38078eace4c0ad33634ed8d6246cd40cb50035c48e5003940d38404f191584059d2757122ee88d794559d1674cd9d30ea1eccc0f3363 ++
      wordBlock 18 9 0xbca936a24edac4c0ccda1e36e88ea883aa253900⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : BetaIrreducible6Modes.m3324.check models[3]! input6=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input7 : Chunk := ⟨342,
      wordBlock 18 60 0x4c9815270589016c2bcd2033485cd4035500d9400dba43744ce5ac39e50eba23ae9139024f6a9595b57345624459b2969025b0b73712d59d356d1d8913648dd9b2b6b5c2e40cbc2b35214d995376555035548d5581d566573903d40d754852d0b4d500394013c604f19167495a56f3280cca173364d4a035712d846f62802ee895674d9d313d63 ++
      wordBlock 18 7 0x133a53b6a8edac3b6b76444d4074dba2⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : BetaIrreducible6Modes.m3324.check models[3]! input7=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input8 : Chunk := ⟨343,
      wordBlock 18 60 0xcd2173500d940f6b4b2d8d8da1b396b0e6ca4c9993902549d159595759162445a4096c2d5b1933481cd2a73712ced875481d540f6485d9530d485376553b635765566ced48d762462d0b4b5002d6b0b5ad358d8d71035c48d79239400ea1b3ac6138404f1813c64559d958405a1016959cca033285ccd935280d5c435712d8c0366882d40f5285 ++
      wordBlock 18 11 0xba8936d64ed953b6b133a22f694bdac3aa20ea89566496b4b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h8 : BetaIrreducible6Modes.m3324.check models[3]! input8=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input9 : Chunk := ⟨344,
      wordBlock 18 60 0x4e9816900cd2173500ce4035910d94036503da4036a882d8d8da1b36c6cdba439e5537494f6895749565655cd1576516b5ccd20750f1d45675503d59d35881d644f6712dad30d485390b8e6ce4ed8d503555e5566cece40f3b63d40d75485d5a34b50035c48ea1b4e101567656101681b5a1016959d9d24b42e2ee89674ccc2a7668d2d40cd795 ++
      wordBlock 18 8 0x2f2a4edac4de49602e36c60ea883aa25374c⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h9 : BetaIrreducible6Modes.m3324.check models[3]! input9=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input10 : Chunk := ⟨345,
      wordBlock 18 60 0x4ce88b0334c0cf501d39a20e9003aa273885d59c35676d9c40b6362e408dba439e50eba44c9993da25a40b3689cdc4b3749d5b476b4c2c0acb9032f0acd99537654e6ce540d5581d566555d9559b3b3903d40d7624635c4138404f1915676561016840cc2b73280d4a035300d4c0b5710d5c4b611bd8a036688d9a24bba24f585674cccc096846 ++
      wordBlock 18 3 0xe02bcd9c0edac⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h10 : BetaIrreducible6Modes.m3324.check models[3]! input10=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input11 : Chunk := ⟨346,
      wordBlock 18 60 0xd940f654bdaa20b4a92ed84bda23686cdba43744ceb4c3ae9139024e9993b614f6893daa549d162445a4096b4ccc91b3266cd2a73b61d41d3515cd49135364d52075503d62076244da46b6b4c2f0acd03536654dd954cd8d5035560755995580796246cd40cb50039400e5034e10158405a10169595a56f30add846f53032d40cea1eccc0f3363 ++
      wordBlock 18 13 0xec2b2c0cf602e36878ea883aa256c2bcd2035246d54036488d92276500⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h11 : BetaIrreducible6Modes.m3324.check models[3]! input11=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input12 : Chunk := ⟨347,
      wordBlock 18 60 0x54901524655e495d10cd2033485d922365003686cdb1b36e90e5ac3ae9132664dd253da255d255794573455d6157591624459b296c2d5b1933712d446f5274d59d35689d5d276485dac6b6b4c2c0acbb6335214dd9538078eace4c0ad33635891b54852d0b4b50035400eb1b4f1816749cca033285ccc033364d4c036300d9a24bba2d9d30ea1e ++
      wordBlock 18 12 0x2f2a4edaa3b6b130365b6ab5b59d9111602e5ab38b48536878ea89⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h12 : BetaIrreducible6Modes.m3324.check models[3]! input12=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input13 : Chunk := ⟨348,
      wordBlock 18 60 0xd940369032d8d8bda235bc4dd1337650e68d3a46936764dd2539025606d595b5719162445a4096c2d5b5933481d43c75159d52075689d5d276485da468b9032f0acd99538078e42e39339503556075599557657302bce40f5235d5217568d2d400b5ac35400d6364f1815676cc2b73280cca173364d4a03611bd85676300d9a27674935e553d63 ++
      wordBlock 18 19 0x133a53b650eda23b690edaa3b6b139925b6a96dacd911932604cd915270589016c2b5b1833485cd4035676⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h13 : BetaIrreducible6Modes.m3324.check models[3]! input13=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input14 : Chunk := ⟨349,
      wordBlock 18 60 0x4d8d5581ecd21752462d204b6362de48b90235bc4da1b36e90e7953a468eb4c3ae91302e4c999507455d25615c59b2969025ad333481cdc4b5159d520756d12ed8ce42e4cd8d3b63540d5579559b3b5035d5217568dd9b38b42d2ee90d63635c41384056101584659d256840cca035300d846f6280d8c036303d9a23330235e54ea1e5a11b3363 ++
      wordBlock 18 7 0xb68935a273676d9118b63539a20e689⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h14 : BetaIrreducible6Modes.m3324.check models[3]! input14=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input15 : Chunk := ⟨0,
      wordBlock 18 60 0x299c0aa60319c11ca84a201467451a214ca8872a61d108ac624300256b496d626c6c9b5c29bc4ab1b2ad84c42d31220c4a8316b4cb4b45b59191046461195b499d926f14a56d2da5518d9467651bc94daa86d721c2d872b61d948898222f68a86e2da590bda4b4b936aa2b1a252a496d126d64cb4c45b4526f24a4692da28b68a427492d324dac ++
      wordBlock 18 60 0x2ab251c2b4a0794992534494d92869921b64870ae1d648a87a4235252049b612a998c54c4634526ca4a409468d536521b618744e23a2909124d94268789ba42ac60c42b31c49181e47191263549d254670530ae1a1e872a222358aa264233930ae4cd22ad8cc48d32b2519124644d2da451bd94dad86d6e1daa876b622668b5924b49251009a64 ++
      wordBlock 18 8 0x31c411c608aa209b6349b3a4d9529a24a6c9⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h15 : BetaIrreducible6Modes.m1866.check models[3]! input15=true := by
  apply ModeRow.check_shared (columns := Suffix21212.fits)
  all_goals decide +kernel

def input16 : Chunk := ⟨1,
      wordBlock 18 60 0x4656d1c2d476b12636499d926f14a06d29184a56d2d644b6954636519d946ca51bc94c2d536a9901e640b991ad664419918666499b5c680d5a9186a991ab59700cdcb4ba407a902ea446e94a8a734a9d94a76b2a035a81daa0f6a846eada5b00aec033b01dac0f6b1326cdaa66345a0f2b153116d1472b5291a4b68946896a46a94a9ab68ac549 ++
      wordBlock 18 60 0x4a0799b6472441c913a46b2a48d6ab2926ca51a354d9466d85ab1a47591467066991aa6072649ca88a7442a4c9b344919124644d191a4b691902b6644d9b5b68079c035a40ae9dada807ac035b1236c5adb32b6cdad472a126894a201467451a21474c642a598d66ab25c074706b1c8d272b2a915ca9526ad61b01d2c54b45b59181b464411918 ++
      wordBlock 18 2 0x49b3acd95⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h16 : BetaIrreducible6Modes.m1866.check models[3]! input16=true := by
  apply ModeRow.check_shared (columns := Suffix21212.fits)
  all_goals decide +kernel

def input17 : Chunk := ⟨3,
      wordBlock 18 60 0x1153045ac84c021ca98ac6243009344a9d64a83caa11aab586c54b052a015ad063481910064601992089c0295b109c04488112a044c91152445ad86d721d94876b2226088bda2a1b8ad662da5909c242f6936aa901ea52a29d94a76b2a01da80d6a076a846ec076b1222c4a8052a4281b0a4684236109d21b1b8b68a427492d32915ba52a6ada2 ++
      wordBlock 18 60 0x49801266092221246869921b64870ae4235a744ea485a9222a48db364a9d6105204281e108d61b618744e23a2936529481b365018d60952449928aa262ac990bca4c2ba7192a4c9ab182c440b33481912089902266112362a648b6924276a40ae94ada76b6a01eab692c035b1236c4a9b12b6ccad050b8181e06344223508bc823a2108cc442b ++
      wordBlock 18 3 0x2a4cea758e4303⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h17 : BetaIrreducible6Modes.m1866.check models[3]! input17=true := by
  apply ModeRow.check_shared (columns := Suffix21212.fits)
  all_goals decide +kernel

def input18 : Chunk := ⟨7,
      wordBlock 18 60 0xc5e53211ac8e9741aad1d33479264079902e646b5991066461999266d71a0356a991ab59700cdc1ad72a25cb4ba407a9d12a76b2a01da80d6a0f6ab192ada5b00cec076b1222c4a8b1327102ec42b7115bc5b5b1712c8077211bc89832270c8d93402bd1a2746f266346c54cc8e8998d266d65a91a703da94a9a856ec549b36b323a4c9bcb4274 ++
      wordBlock 18 60 0xb10af1266c88d5aacaa7587479466d86cd94c9b29aa6072a229d10ab1831710d1a21902b6644d991a6686d9b1b68079aa1b6ad6dc035a40ae9c2da76b6a01eb00d6c48db12a6cc2db32b7102bc40b7201ec899b2274c98db2676d00d74636d1bd990a966359a0f16ab25aba2703c9c8d272b2a915ca73469d64a8566a549ab586c074b152f11ac⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h18 : BetaIrreducible6Modes.m1866.check models[3]! input18=true := by
  apply ModeRow.check_shared (columns := Suffix21212.fits)
  all_goals decide +kernel

def input19 : Chunk := ⟨8,
      wordBlock 18 60 0x108cc442b1153045ac872a61cd18744222f28ac624300c42a71159c5e53211ac8e9741aad1d3015ad06348195b0898023640a460295b109c04488112a045498686e1b5c870b61d94876b2226088bda2a1b8ad662da5909c24b4b932b64daac407b10adc446f115bc5c4b215bc89832364c9bc7402bd02b62b1a052a4291a108d84274909d24b4c ++
      wordBlock 18 56 0xc4d8c4910849821d648a9824235c49831264c499b468d0a078423586d861d139365326cad0913467404d9018d609524454b123484992872a22a8992a224c2b9334b1710c9a2747120644c22661123444a98899a2ba48b1922da4c40af201ec899b22f6c99db4035d1bc746f6050b8181e063441959088d422f208e88281d⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h19 : BetaIrreducible6Modes.m1866.check models[3]! input19=true := by
  apply ModeRow.check_shared (columns := Suffix21212.fits)
  all_goals decide +kernel

def input20 : Chunk := ⟨10,
      wordBlock 18 60 0x26990ab1a2ae88c5ac319c11959472a126894a201467451d3310a9c45671794c846b23a5d06ab474cd1e4894a8256b496d626c6c9b5c29bc4ab1b2ad84aba431220c5ad32d2d16d6464611c2d47651281b4a461295b51b2946f2530b7101ec42b7115bc5b5b1712c80d72364d00af40add1b291ca9252a496d129bc8c67632d3116d14b68b4274 ++
      wordBlock 18 52 0xc4d8d26ce53654942b2aa24aac9470ad26c94a07949105244d4cd25364b26c9d03cb468d26d84a6ca2a998c54c4634526ca4a409468d5365326ca25c409a1e298d4ab18498d5281d4a5652c60530af1364c5c43468831234c4a932b251913476ab102bc5b4b201ec89db22f6d00d742f6d1bc746f6⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h20 : BetaIrreducible6Modes.m1866.check models[3]! input20=true := by
  apply ModeRow.check_shared (columns := Suffix21212.fits)
  all_goals decide +kernel

def input21 : Chunk := ⟨14,
      wordBlock 18 60 0x2ee90d48135400d6d135bc4d71239234e50039b28eb4c4e10139024f1913da24f6a95636559d956d156101591359b2967495a06d68405a46a32668ca023b618f68a52369491252749734a5d949891262809aa266b4c9ad70e4465621633032d100ba642ed8cd44035214e44039b3938804e40d58805765566ce5a20233008ed8e5300976566300 ++
      wordBlock 18 52 0x8c8d65a1e9b0acb6f136d6536f25b6a96dac8ce8a5b5c9b6b0e6d63ab395795576963b4b8f58ce5ad5656e32f62d214e6c93ad2ceb594f69556d6563495d925a40e3b648f6963dac9491a6b4b2d0acb50336990ea1e4da253c2b558d5681e8cc0a3c2b948d652859a87a6ace9b448b42d2d204bb61⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h21 : BetaIrreducible6Modes.m1866.check models[3]! input21=true := by
  apply ModeRow.check_shared (columns := Suffix21212.fits)
  all_goals decide +kernel

theorem span3324 : BetaIrreducible6Modes.m3324.Ranked models[3]! BetaPrefixes.p331 121 136 :=
  ((((ModeRow.Ranked.leaf (j:=121) (ids:=BetaPrefixes.p331) input0 (by decide +kernel) h0).append ((ModeRow.Ranked.leaf (j:=122) (ids:=BetaPrefixes.p331) input1 (by decide +kernel) h1).append (ModeRow.Ranked.leaf (j:=123) (ids:=BetaPrefixes.p331) input2 (by decide +kernel) h2))).append (((ModeRow.Ranked.leaf (j:=124) (ids:=BetaPrefixes.p331) input3 (by decide +kernel) h3).append (ModeRow.Ranked.leaf (j:=125) (ids:=BetaPrefixes.p331) input4 (by decide +kernel) h4)).append ((ModeRow.Ranked.leaf (j:=126) (ids:=BetaPrefixes.p331) input5 (by decide +kernel) h5).append (ModeRow.Ranked.leaf (j:=127) (ids:=BetaPrefixes.p331) input6 (by decide +kernel) h6)))).append ((((ModeRow.Ranked.leaf (j:=128) (ids:=BetaPrefixes.p331) input7 (by decide +kernel) h7).append (ModeRow.Ranked.leaf (j:=129) (ids:=BetaPrefixes.p331) input8 (by decide +kernel) h8)).append ((ModeRow.Ranked.leaf (j:=130) (ids:=BetaPrefixes.p331) input9 (by decide +kernel) h9).append (ModeRow.Ranked.leaf (j:=131) (ids:=BetaPrefixes.p331) input10 (by decide +kernel) h10))).append (((ModeRow.Ranked.leaf (j:=132) (ids:=BetaPrefixes.p331) input11 (by decide +kernel) h11).append (ModeRow.Ranked.leaf (j:=133) (ids:=BetaPrefixes.p331) input12 (by decide +kernel) h12)).append ((ModeRow.Ranked.leaf (j:=134) (ids:=BetaPrefixes.p331) input13 (by decide +kernel) h13).append (ModeRow.Ranked.leaf (j:=135) (ids:=BetaPrefixes.p331) input14 (by decide +kernel) h14)))))

theorem span1866 : BetaIrreducible6Modes.m1866.Ranked models[3]! BetaPrefixes.p33 0 7 :=
  (((ModeRow.Ranked.leaf (j:=0) (ids:=BetaPrefixes.p33) input15 (by decide +kernel) h15).append ((ModeRow.Ranked.leaf (j:=1) (ids:=BetaPrefixes.p33) input16 (by decide +kernel) h16).append (ModeRow.Ranked.leaf (j:=2) (ids:=BetaPrefixes.p33) input17 (by decide +kernel) h17))).append (((ModeRow.Ranked.leaf (j:=3) (ids:=BetaPrefixes.p33) input18 (by decide +kernel) h18).append (ModeRow.Ranked.leaf (j:=4) (ids:=BetaPrefixes.p33) input19 (by decide +kernel) h19)).append ((ModeRow.Ranked.leaf (j:=5) (ids:=BetaPrefixes.p33) input20 (by decide +kernel) h20).append (ModeRow.Ranked.leaf (j:=6) (ids:=BetaPrefixes.p33) input21 (by decide +kernel) h21))))


end Seven.GateBits.BetaIrreducible6Rows14
