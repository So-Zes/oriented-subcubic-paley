module

public import Draft.Core.GateRowsData.Suffix311111
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.BetaIrreducible10Modes
public import Draft.Core.GateRowsData.BetaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.BetaIrreducible10Rows24

def input0 : Chunk := ⟨318,
      wordBlock 18 60 0x1530454c91552c59431654c634418d90638419324654b1a30869851a648699d1ad7232268c8ba32368cb1a32e68e89a3a818ea863ae18eb9a3c2d8f2b63cd2940ce54819686e5a8196a265ad196bc65c139734a6a899b0b66c859b2366cadcc2b7312accd933481ce2075113d44cf515cd4d135503d640f5913d82b7614cd856f6303dad33611a ++
      wordBlock 18 51 0x3632b990af68addac0c34f10e3c43ace14d70555b16bc45b941754c655b1ad2e30f68ea823c258f29652c694b5a5ad69708e6a0b9b0566c9d9b29738a9d4d535b13d8c6f6503d952f688ddad2c32c60cb9832f60d3a435410d52435610e34439820e64839aa0ed8452f614d0c536414e105394⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : BetaIrreducible10Modes.m2550.check models[3]! input0=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input1 : Chunk := ⟨319,
      wordBlock 18 60 0x18d9065851963465ac196b466ca1ab286b5c8c0ba32268c8ba32368ca1632c68cb9a3a268ea263aa18eb3a3cd18f3863cea940ce528095bc65a1b96a065ac996b46621d9921666ca9a86e6c1d9b0b66c8d9b2b66cd2cca033364cda073712d444f5133d45735174d4c4f5363d5a075689d5d535774d846f6303d8d936485d9a24654c9ab2b5303 ++
      wordBlock 18 50 0x16b186ac296b1a602b0db2836f10eb383b4914d70555c1ad2c6b9a8eb1a3af68f28252c69684e5ad6990766ac29b2766cc2cd21736a1cdcab3771d4c6f5500d55135744d852f635bd8d8f64add9d936b4b0cb1832f60ce9435ad0ed843ba214bd8538414e50554415530558415e505d94⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : BetaIrreducible10Modes.m2550.check models[3]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input2 : Chunk := ⟨320,
      wordBlock 18 60 0x17650634418d9064c919570658d196b065ad1a30868ca1a56c69921a66a302e8ca0232858f0b63cd28f38a3cea940ce50f195b465c1398076621d99216648d9b0766c2d9b2b66cd2cc5873285cd20734a9cdd875113d446f5133d456f5171d4c035344d4d935481d5a075689d5d475903d82376485d9237654cd9a176689195326285cc2a7668d ++
      wordBlock 18 57 0x332b5d557034f60dbd8398514d7054c61557056d615bd865a51a52e30f68c8d636f68f0963ca595b5a56f69706e5c23988b73171cd4033561cddc73885d4c435354d4d73554cd646f612ad852f64add9403655c0ce9434c60d33834ee0d58435ad0e30839820e64839aa14dd0538414e5053a41530454c91561059431654c5992⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : BetaIrreducible10Modes.m2550.check models[3]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input3 : Chunk := ⟨321,
      wordBlock 18 60 0x1530454c916358599218d90638218e1064c91952465851963465ad19b2868ca1a648699a1ad72302e8c89a32368ca0232c68d2063a268eb3a3ae694bca5a1b968ce601d98b0a648599236668d99b2a6a1bcc5873481cda273702cdc4b3761d444f515cd4c4f5363d52075712d5d2760add846f631ad8d936485d92376685da40833a2d4c0f6302 ++
      wordBlock 18 47 0x2541e0d61435a514d7054c6153d858c616d705b9418d6c63aa8da063af694b1a5a1396b3a5ad69907736a1cdac73771d4533531bd4d535b5cd852f64add9ab76918dad2c32c60cb9832f60cea834ce0d3a435410d6b438c60e35839820e6a852f614d10536414e105394⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : BetaIrreducible10Modes.m2550.check models[3]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input4 : Chunk := ⟨336,
      wordBlock 18 60 0x36e90e40d39614e58d396b4e78d39e54e9023a86ceb8c3ae70eba44c0b932464c999362e4d8d936464d9d93749540cd5074548cd524455dc558135606d58335650d59535704d5d535758d601d58571660d5a56d6c2dcc4ab3161ccd933481cda073761d44cf515cd4d135481d5a0756b1d5d475903d8c0f648dd9a176689da2176b4cd4c0f668d ++
      wordBlock 18 57 0x3632b2e61538354e9d8b5a52f694db8439eb4eb033ae10ed023b688edad4c1b930764c585322e4c9d9366e4dd453a464ed915a4456d315d435a9116b64cc28730b1cc5273561ce2173912d444b5912d6d33614bd92276549d9ab7688ddad2f6b642d6b4b6362e408ba262ee90bda22f6a8d6363640cd9133686cdb1336c6cdb94⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : BetaIrreducible10Modes.m2550.check models[3]! input4=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input5 : Chunk := ⟨337,
      wordBlock 18 60 0x36c4cdb1b36e50dd9439034e58539634e5ad39c08e70a39c48e78a3a408e91a3a86ceb8c3ae9132464c999362e4d8d936664d9d9382e4e9993c2d4f5915233549115636561195c445755162445ad316c1d5b0b56c64cca173364cdc4b3902d444f511bd44cf515cd45d35374d5c435712d846f614cd8d93654cd9a236902da4693846d4c0f6285 ++
      wordBlock 18 56 0xd84acb5a52e448ba362f694d19439ea8ea0b3ac0cedad4c0d930664c1d932364e1b938764e9193b644f095564656059581e561595c60575716b4b5b1b16d445b5533164cd217370ace44b514cd45935480d55135912d6d73614bd8ab76b4b2c0b8b6362dc08b7922de88b9022e898bba435400d584358d8da1b368ccdb03⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : BetaIrreducible10Modes.m2550.check models[3]! input5=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input6 : Chunk := ⟨338,
      wordBlock 18 60 0x396b4e78d39e54ea1b3ac61362e4d91936664d9d937494e10139414f0b53c64549115274558d9574955dc558135606d58335650d59515654d595b571115c5458911660d5a565695b5b0b56c64cc5873280cca173481cda073761ced875159d4d135374d52075681d5a2756b1d5d475881d640f608dd82b7635cd9a1766892d0b8d503cc2a76285 ++
      wordBlock 18 54 0x4f151501eccad4b5a52f694d81b36ccce7ad3ac0ceb083b6b0edad4c19930764c5855076598b569435ad256b59cc28732a5cd58738a9cea073a89d4d535b5bd6d8f6089d8ab7655cda40f6a88dac6f6b4b2d400b63635610d6363640cd9133686cda3336c0cdb1336c6cdd9438074e40d3940ce58c39634e5ac⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : BetaIrreducible10Modes.m2550.check models[3]! input6=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input7 : Chunk := ⟨339,
      wordBlock 18 60 0x39034e41d39614e58d396b4e70239c28e78d3a468eb023ae30eb9c3ae8932464c999362e4d8d936664d9d9382e4ed85563655951574955d455840561195c4457551601d598356b5c5b1116c64cc5873280cd2073681cdc4b3761d42c75159d520756b1d5d27574cd5d53609dd82b76685d9a276902dad70b42e2ee8938464f585674cd8c0b668d ++
      wordBlock 18 52 0x34078d81ed8ca8d03635e10db843b6a8edac4c1d9322e4c8d938764f505524656059581e561595b5c575115d5c580b5662dcc28730b1ccccb3561cdccb3912cea073a89cea875151d4cc35764d64035910d644b5a89d6d335b5cd6d936149da460b02e2d6b4b6362ec08bdaa35c40db9437650e01d⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : BetaIrreducible10Modes.m2550.check models[3]! input7=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

theorem span2550 : BetaIrreducible10Modes.m2550.Ranked models[3]! BetaPrefixes.p331 118 126 :=
  ((((ModeRow.Ranked.leaf (j:=118) (ids:=BetaPrefixes.p331) input0 (by decide +kernel) h0).append (ModeRow.Ranked.leaf (j:=119) (ids:=BetaPrefixes.p331) input1 (by decide +kernel) h1)).append ((ModeRow.Ranked.leaf (j:=120) (ids:=BetaPrefixes.p331) input2 (by decide +kernel) h2).append (ModeRow.Ranked.leaf (j:=121) (ids:=BetaPrefixes.p331) input3 (by decide +kernel) h3))).append (((ModeRow.Ranked.leaf (j:=122) (ids:=BetaPrefixes.p331) input4 (by decide +kernel) h4).append (ModeRow.Ranked.leaf (j:=123) (ids:=BetaPrefixes.p331) input5 (by decide +kernel) h5)).append ((ModeRow.Ranked.leaf (j:=124) (ids:=BetaPrefixes.p331) input6 (by decide +kernel) h6).append (ModeRow.Ranked.leaf (j:=125) (ids:=BetaPrefixes.p331) input7 (by decide +kernel) h7))))


end Seven.GateBits.BetaIrreducible10Rows24
