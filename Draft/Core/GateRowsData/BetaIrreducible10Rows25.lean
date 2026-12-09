module

public import Draft.Core.GateRowsData.Suffix311111
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.BetaIrreducible10Modes
public import Draft.Core.GateRowsData.BetaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.BetaIrreducible10Rows25

def input0 : Chunk := ⟨340,
      wordBlock 18 60 0x358d8d7123640cd9133686cda3336c0cdb1336c6ce5003940ce70a39c48e78a3a074e91a3a86ceb184c91932664d8d936664d9d939414ed853c2d540cd5636559c158135611959515654d595b5704d5d535758d69595b0b73481cdc4b3881ced875133d456f5280d4c035481d5c4b608dd82b7615bd8a036688d9c2b6885da4693846ccc0b6302 ++
      wordBlock 18 60 0xd8cab68ad2d898bda535cc8dd12390ace7823a614ea0b3ac0ced023b648eda23b6b5322e4c8d9386e4e1d939514e9813c25559195d43580b5682d5ad2d6c0d5b52f3489cd587370ace2a73a81cea875112d458f5312d5527554bd644b5a89d6c4f610ad844b6489d9527654bd9c03688ddaa236a89dad276b4b2d8d8b7022de88b7aa2f688bdaa ++
      wordBlock 18 6 0x2c694b98535c2b30b5d5c2b5889⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : BetaIrreducible10Modes.m2550.check models[3]! input0=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input1 : Chunk := ⟨341,
      wordBlock 18 60 0x39c08e78a3a86ceb023ac60eb8a3ae30eb9c3ae89302e4c91932664dd2538404e5053a664ed855033541d152445591156545604d581b560cd58405650d59515654d5c44571515c6458911681b5a1016c445b1933364cd20734a9cda073702cdc4b3761d444f5133d45735313d520756b1d5d335751d846f614cd8c0f6689d9c28d7944f585674c ++
      wordBlock 18 54 0xd8cad39714e9d9614b5a02d682bd84acba36390ace78239ea8ea0b3b6a930364c19930764c8b932764dd0537714e9193d415b1b33561cdac738a9cea073a89cea875164d5d935a89d852f6489d9527654bdaa236a89dac0b6b4b2c0b8b5002e898bda22f6a8d4333640cda1b368ccdb1336c6cdba437650e503⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : BetaIrreducible10Modes.m2550.check models[3]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input2 : Chunk := ⟨342,
      wordBlock 18 60 0x396b4e70239e28e81d3a408eb023ac28eb8c3ae70eba44dd253b614f0b53c60540cd524455911565455d3158135606d58335650d59535656d5c4457151601d5a56d6c445b1933280cca173364cda073712cdd873b61d446f5133d456f5300d4d135374d5a075689d5d27608dd82b7615bd8d93654cd9c2b6712da2176902da468bba23ac695674 ++
      wordBlock 18 52 0x2c69530354e0d53b41588b730b5ccad4b5a52f694db9c3b6b537414f505566456d71602d5a0b56c0dcc44b32a5cd21736b1cddc73885ce44b3a81cea275112d458f554cd6a075a89d8ab7688dda448b5002d6b4b7aa2ec08bdaa340ccd50035610d9033644cdb943744ce40d390b4e58439614e58d⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : BetaIrreducible10Modes.m2550.check models[3]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input3 : Chunk := ⟨343,
      wordBlock 18 60 0x3640cd9133686cda3336c0cdb1336c6cdd9439034e50339630e58d396b0e5ad39c08e71239e28e7923a468eb183ac6d32664d8b936364d99936764e0b939414ed853c604f1915244549d156705604d581b5611959515654d595b571115c545a565695b5b0756c2dcca173481cdc4b3b61d4d135481d5c4b631ad8d93670ada408d5034e11b6285 ++
      wordBlock 18 57 0xd70a5a02d682bd9ca8b5a52d898bda535858d81b360cce7aa3a06ce9123a82ceb033b6b538764e9813c25549916c0d5b1b33332cd2273561cda033732ce2a73a81cea875312d4d535489d55335680d5cc35b49d6d6f5b63d8ab76489d95736680d9c036a88daa276b4b2d400b5ad2d8d8b7022de48b7a2350ccd584358d8d792⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : BetaIrreducible10Modes.m2550.check models[3]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input4 : Chunk := ⟨344,
      wordBlock 18 60 0x39034e50339634e5ad39c08e78d3a86ceb023ac28eb8a3ae70eba44c0b9362e4d8d936464d99936764e1013941558d9565455d2557715604d581b5654d595b571115c5459835681b5a565695b5ad316d5ccc5873481cda073689cdc4b3761ce2075159d45c75481d5ac7574cd62075903d823760add9a176689d9c0b6b5c2ee88d5034f585674c ++
      wordBlock 18 42 0x4e5c5501e5a02f5889d6cccb5a535e10d81b3b6a930664c1d931614f5055076598b56c6ccc2873732ce2a73a81cea273aa1d6a275b1bd6d736149daa236b02dad2cb6362ec08bdaa358d8d9033644cda1b368ccdb0336c6cdb9437650e01d⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : BetaIrreducible10Modes.m2550.check models[3]! input4=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input5 : Chunk := ⟨345,
      wordBlock 18 60 0x3744ce70239e28e81d3ac08eb0a3ae28eb9c3ae8932464c999362e4d8d936664d9d9382e4ed853c2d540cd564455d25575155dc558135610158465654d595b571115d545758d695b5ad716c2d5b19330adcca033681cdc4b3749cdd873b61d44cf515bd5ac75710d5c4b5749d82b7615bd9a23670ada2176b1a2ee8938464f585674cd846b6302 ++
      wordBlock 18 49 0xb0352c694b9853a03530354ed07632ad9cab68ad2c688b61636e10db9c39e08e9003a614edad4e1d93d4154919602d5a52d6c0d5b1b33112cda873885ce44b3a81cea273aa1d444b5132d458f52b0d644b5b5cd852f6700da2376b022d8d8bb022f6a8d6363640cd91336e50dba4⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : BetaIrreducible10Modes.m2550.check models[3]! input5=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input6 : Chunk := ⟨346,
      wordBlock 18 60 0x2e408ba262ee90bda22f6a8d4333640cd9133686cda3336c6cdb943744ce5033a074e9023ae30eb9c3ae9132464c99938404e5053b61540cd50745491152745604d581b560cd58405650d59535754d5d6358075615c5891168405a56f30adcc4ab3364cd2073b61d446f5133d45735173d4c4f5344d4dcf5481d640f608dd82b76303da214d503 ++
      wordBlock 18 60 0x4e9d9614bcc2d76889da2b4ba362f694d833390ace50b3a614ea0b3ac0ced023b688edad4c0d930764c8b932764e9193c255652d5a445750d602d58531682d5a50d6a445ad916c0d5b52d6d63cc44b34a8cd58738a9ce44b3a81cea873b49d444b514cd52275912d6a27614bd85936488d92276549d952f688ddaa236b4bdad90b02e2c6a8b500 ++
      wordBlock 18 7 0xb835d8cacb1922c694b9854e0d53971⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : BetaIrreducible10Modes.m2550.check models[3]! input6=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input7 : Chunk := ⟨347,
      wordBlock 18 60 0x39634e5ad39c08e70a39e28eb023ac28eb8a3ae70eba24c0b932464c99937494e9993b614f181523354911527455911574955d31575155dc55c44571515d515ad316c1d5b0b56c44cca173364cda0736a9cdc4b3761ced875113d446f5133d45735313d4d135681d5ac75749d846f614cd856f6303d9237654cd9a276b1adad30bba235e513d61 ++
      wordBlock 18 56 0x4e9db32b5d5573612b2d694ba3636e30e7aa3a82cedad4c0d930664c1d932764dd0537714e9193d415757166645b0373164cd21736a1cdac73a81cea275544d5d135a89d6c0f5b13d6c6f5b5cd852f62addac0b6b4b2c0b8b5002d6b4ba262f6a8d03335610da1b368ccdb0336c4cdb1b36e50e40d39074e50039610e585⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : BetaIrreducible10Modes.m2550.check models[3]! input7=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

theorem span2550 : BetaIrreducible10Modes.m2550.Ranked models[3]! BetaPrefixes.p331 126 134 :=
  ((((ModeRow.Ranked.leaf (j:=126) (ids:=BetaPrefixes.p331) input0 (by decide +kernel) h0).append (ModeRow.Ranked.leaf (j:=127) (ids:=BetaPrefixes.p331) input1 (by decide +kernel) h1)).append ((ModeRow.Ranked.leaf (j:=128) (ids:=BetaPrefixes.p331) input2 (by decide +kernel) h2).append (ModeRow.Ranked.leaf (j:=129) (ids:=BetaPrefixes.p331) input3 (by decide +kernel) h3))).append (((ModeRow.Ranked.leaf (j:=130) (ids:=BetaPrefixes.p331) input4 (by decide +kernel) h4).append (ModeRow.Ranked.leaf (j:=131) (ids:=BetaPrefixes.p331) input5 (by decide +kernel) h5)).append ((ModeRow.Ranked.leaf (j:=132) (ids:=BetaPrefixes.p331) input6 (by decide +kernel) h6).append (ModeRow.Ranked.leaf (j:=133) (ids:=BetaPrefixes.p331) input7 (by decide +kernel) h7))))


end Seven.GateBits.BetaIrreducible10Rows25
