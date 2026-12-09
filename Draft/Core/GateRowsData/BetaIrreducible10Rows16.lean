module

public import Draft.Core.GateRowsData.Suffix311111
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.BetaIrreducible10Modes
public import Draft.Core.GateRowsData.BetaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.BetaIrreducible10Rows16

def input0 : Chunk := ⟨140,
      wordBlock 18 60 0xd240b491224078902e246b0941e256b4961625e549b1b26e90a03529694a5ad2a074aa1e2ac6caba42b694c42d316b4c6363282cca3332c2ccdaa44079162e45959167646075195b470ad2035499d9281b4a56d2c1d4b0952d63500ad4033508cd4749520cd494bc446b111bc82b720b5c85732161c8d93268dd02b74133d1a274749d2d2c942e ++
      wordBlock 18 54 0x246889192250989626266a89da2441992b4cca2372b4c246a89912266489a16268989d92276a8a58d31e34c90332448c91332ccccd13441b9122e44999164645999166e489d1282d4ad71402e501d942765250d4953c444b1354c644f191ac82972149c8d73248dc9a1726a5d042b4113d0c4f432bd12a74771⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : BetaIrreducible10Modes.m2550.check models[3]! input0=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input1 : Chunk := ⟨141,
      wordBlock 18 60 0x31cc8c7923282cca3332c2ccb1b44079102e458b91636460b9185646d711c50471811c6847551263649981281e4a1012c1d4b0952d64500ad4033508cd4270521014870531a31280c4aa31318c4d9314a8c6463215cc8a1722a5c8ad72300c8c632330c8d93411bd04af4133d052f42a8d0ac344a8d1ac34710d2d2c95ac268794670c45731710 ++
      wordBlock 18 48 0x5054d10664ad3316a0ca2232b4cd054c9992268d8a508296351266459991a66481d12b5c500d9414b520bb18a8c923726a0d044f4313d12034910240b891ac25e48991026e90a41d290d4a50029694a5ad298d8a9182a878ab1b2ae90ada531420c5ad318d8c70831c28c710⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : BetaIrreducible10Modes.m2550.check models[3]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input2 : Chunk := ⟨142,
      wordBlock 18 60 0x29694a7a52a86cada531400c50b314a0c5ad318d8ca0b328cccb0832c6d102e45859162e45959181b461011850471411c54471811c68480752035488d527494a10128584a1c12c1d509c14749520ad48335210148705256d4b4b530b712a8c52a31918c6c63209dc82d72161c8a972364c9ac72918d02a740add0a034488d1a374749298d4ab18 ++
      wordBlock 18 47 0x90262509896264419b288829634ab083244ccb13449811666459b91a6047161260d498b547715204d49435254d4a705314318a8c923726a5caa232aa0d023740b1d02d74149d05c74310d1dc74913d2c6c901e240b897952644099182686c9b1027440a01d29074a500⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : BetaIrreducible10Modes.m2550.check models[3]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input3 : Chunk := ⟨143,
      wordBlock 18 60 0x29e94aba4316b4c63531c40c71231e28cb0a32e29101e458b91816460b9184646159185846d711c54471b11d64480752035485652260489c12660499d927494a0792840509c1463551d254840c4aa31300c4c6316a8c5d53209dc82b720b1c85872280c8ac32318c9cc32761d02b742a8d0ac34330d1a3746b0d1c4b4749250b8a635c5c432159 ++
      wordBlock 18 57 0x94262768910664ad31417151d4716a0ca2232b4cd0274999226c489ba2274489daa29634ab9c441b9126645999186e480b5274c4ad712d5c501d94668521414b49c4a83208dcad732b64d02c740b5d05274171d0c434328d12274549d1dc74910d2a274b0ad2d24902e25e48981e264409b1a26e709dac28074a03529074a5a5⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : BetaIrreducible10Modes.m2550.check models[3]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input4 : Chunk := ⟨144,
      wordBlock 18 60 0x318d8c7103282cca3332c20cb1b458b916564607518464614118564656d1c2b4807520354898122704a1012a604ad652b614b075402b500cd4270520ad48335210148705252d495b52d2d4d4bc42b7111ac446f115bc4a0312a8c4c0314a8c6463209dc82b720b5c9a232730cac63414bd0c0b454bd1aa34710d2a2097102ac6126704a0754670 ++
      wordBlock 18 49 0xa18d48034919227689280dc5a831aa0d054c982e266489d92276a8a1a52ac21126645999186e4758d26665254f1112c44ab1700c62a3208dc92232549c9a832700caa232aa0d044f4680d244c942b25e48981e2686c9b1028074a03529400a6362a074aa1b2b694c1aa310ccc503⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : BetaIrreducible10Modes.m2550.check models[3]! input4=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input5 : Chunk := ⟨145,
      wordBlock 18 60 0x31cc8c7aa3282cca3332e28cdaa44079102e4595116744610118584656d1c54471b11d5447591274949dc5281b4a10128584a9812b594ad852c644b5652d64500ad403351d25481b520cd4840521c314a8c5c4b1754c64431b18c846f215cc8d932689c9ac72761c9dc72918d04af4133d052f415bd05cf4333d152f4689d1d274b4b2ac60c42b ++
      wordBlock 18 57 0x9da2441992b4cc6a8324a0ca2209ba2274489daa2acc0c913441b9122e448d91266459b1207449d314236509d948505254d4a70c44af18a8c92232681c9d332764c9dd32a88caa832aa1cad274113d0c4f432bd1dc748a8240b8942b25c48979226440991826c409ba429400a5182a86caa1e2ae90c5003140cc508314a0c70a⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : BetaIrreducible10Modes.m2550.check models[3]! input5=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input6 : Chunk := ⟨146,
      wordBlock 18 60 0x32c291654459d1181b46075195b46d711c2b471411c6048075203549d25281b4a0d52b594b0752d59500ad4033509c147495206d482b520cd494bc42b7111ac446f115bc4a0312a8c4c031310c4d7314a8c5c4b209dc82b722a5c8c632330c8d9326b1c9d872771cad8740add04af4133d05cf4280d0ac34689d1c2b474925e51281d4b1814c2b ++
      wordBlock 18 50 0x2464899aa276892b4cca2372b4c246a8999226e889daa3244d126049d3148135254d4b495304d4c50c444b1328c8237248dc9d93289dd044f4310d1dc74a8925460952825c48979225eb09b1a26e90a01d280d4a50029460a5a52ae90c033310b4c50031420c528316b4c73231e28c7aa⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : BetaIrreducible10Modes.m2550.check models[3]! input6=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input7 : Chunk := ⟨147,
      wordBlock 18 60 0x316b4c63631c20c78a31ea8ca0b328cd1616458b91636460b918464656d1c50471511c60471a11d54488d526764a07928584a1c12a604ad652b614b0752d645206d482b521c1494b5256d4b4b530b712a8c4c03135cc52a31b18c8a972330c8d932688ca4632b18cad8742a8d0ac344a8d152f46b0d1c434732d2d2c9b182ac612c60519c31710 ++
      wordBlock 18 48 0xc5a832888260b8999226c4ca42529634ab082acc0c833334411266459991a604716146685204d49535314312a0c5a0318a8c9217248dc95272559c9a0326a0c9c032a88d0c434913250ac95282585897922607899102686ca41d290d4a50029694a6362a460c43331400c528⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : BetaIrreducible10Modes.m2550.check models[3]! input7=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

theorem span2550 : BetaIrreducible10Modes.m2550.Ranked models[3]! BetaPrefixes.p331 54 62 :=
  ((((ModeRow.Ranked.leaf (j:=54) (ids:=BetaPrefixes.p331) input0 (by decide +kernel) h0).append (ModeRow.Ranked.leaf (j:=55) (ids:=BetaPrefixes.p331) input1 (by decide +kernel) h1)).append ((ModeRow.Ranked.leaf (j:=56) (ids:=BetaPrefixes.p331) input2 (by decide +kernel) h2).append (ModeRow.Ranked.leaf (j:=57) (ids:=BetaPrefixes.p331) input3 (by decide +kernel) h3))).append (((ModeRow.Ranked.leaf (j:=58) (ids:=BetaPrefixes.p331) input4 (by decide +kernel) h4).append (ModeRow.Ranked.leaf (j:=59) (ids:=BetaPrefixes.p331) input5 (by decide +kernel) h5)).append ((ModeRow.Ranked.leaf (j:=60) (ids:=BetaPrefixes.p331) input6 (by decide +kernel) h6).append (ModeRow.Ranked.leaf (j:=61) (ids:=BetaPrefixes.p331) input7 (by decide +kernel) h7))))


end Seven.GateBits.BetaIrreducible10Rows16
