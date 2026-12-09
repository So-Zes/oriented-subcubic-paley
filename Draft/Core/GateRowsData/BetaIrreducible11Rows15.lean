module

public import Draft.Core.GateRowsData.Suffix32111
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.BetaIrreducible11Modes
public import Draft.Core.GateRowsData.BetaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.BetaIrreducible11Rows15

def input0 : Chunk := ⟨318,
      wordBlock 18 60 0x94b1a6a0b9b3a833a40e34863a41952c6b4c8c0ba5a1b96a265ac99aa226cad9b34b3481cd2a73881d45735481d540f5913d82b7615bd8c0f6364da217691adad325ad99880e6c95cd5a432e60d30434e90d504398214e1054c11550459511654c69828c89a32e68e89a3aa18eb863ce29704f312ad44cf5333d4d135374d4c0c356914ed23206 ++
      wordBlock 18 8 0xd646f6503195af616bd8c8c398514b185d53⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : BetaIrreducible11Modes.m2532.check models[3]! input0=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input1 : Chunk := ⟨319,
      wordBlock 18 59 0x5ade1ad2e5ace0ce14358514b185d549a82f36b1cdc2833a50ed84554c15e505d949686e5ac99b0b66cadcca173300cda27511bd8d93648dd9c4a6c95ccc833691cec8832c60cb98558418e10638519510658c1963632268e89a3ae68f2863ce9d44cf5333d4d0f5373d5ac75754d5dd3670a195325cd19ab2b62858c81a5203988166ada⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : BetaIrreducible11Modes.m2532.check models[3]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input2 : Chunk := ⟨320,
      wordBlock 18 60 0x9b38a6ceacc2c73171cca973541cddc433a518e9634818f2a256d199a366cadcca033300ccd93511bd456f5364d644f60add8c036364d9533691a8c81634069724260da9b2573320cda4766950d31834ee0d50438c214dd053841551055841650c59531963068c21a60a3ce29704f312ad44cf5173d5ac7575119533668d0d5a66205cc5a75691 ++
      wordBlock 18 11 0x236f69406f591b0ced7616b153185d5419e3469438c8963c25⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : BetaIrreducible11Modes.m2532.check models[3]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input3 : Chunk := ⟨321,
      wordBlock 18 60 0x1ad2e36361637a5aded85ac358594b1a640d9a82f3541cdac737711635866ca8cbda3ace95b465a1b99a3666cad446f515cd82b7615bd8d93648595a466203cda4763220cb9834ee0d50438c60e608534414e1054c118e1065851963468c21a60a32c68cb8a3a2698b0b50b1d44cf5174d4d0f5373d8d1033a2cc2a73302d4c0f615c14ed35691 ++
      wordBlock 18 2 0x958585b5c⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : BetaIrreducible11Modes.m2532.check models[3]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input4 : Chunk := ⟨336,
      wordBlock 18 60 0x3ac2d37714f09556565a50d6a5ccc2c73171d8264b6362e408d91336e90e9024c9993a66541d1567655d25695b5ad716c2dccd933481d446f515cd82b76303d9d276b4c2f488d1b43600d31694d93938055a93336912e898e40d39614e58d39e34eb8c55d4558135650d59535704d660dcc4ab5133d4dcf5751cc2a75303d84695803cc5a75691 ++
      wordBlock 18 6 0x2f648ed924c1db3885d85acbd2a⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : BetaIrreducible11Modes.m2532.check models[3]! input4=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input5 : Chunk := ⟨337,
      wordBlock 18 60 0x2d0b4b6362de48b90235c40da1b36c6cdba439c48e91a3a86d32664d9d93d64559c156765610158465759168405b0b56d64cca173712d446f515cd5c4b615bd9217654cd9a23691adad30b806346d1364e5601962055a933316cd5a40ba2635610e58439614e58d39c28e78a3ae30eb9c571515d54d45cf5174d4d13670ad857363024e01b3322 ++
      wordBlock 18 14 0x585acbda54c1db348556933616b35858db9c3a668ea0b4e05951745b0575544⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : BetaIrreducible11Modes.m2532.check models[3]! input5=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input6 : Chunk := ⟨338,
      wordBlock 18 60 0x5b1b330b1cc5c732a5cddc760992d8d8d6363644cda1b36c6ce5003940ce7953ac6136764e1013b614f0b53c6454911567659d25681b5a101695b5b0b56d64ccd933481d456760add8d936485d9a24bb2036c8f3320cda44d58439034e58439634e78d4e50557515604d59435654d5c5457551660dd45c753442d0b8b4063500d5803cc5a75691 ++
      wordBlock 18 11 0x13c5437690eda43b6b13076da40f6b4b4c814eb0b4f0956943⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : BetaIrreducible11Modes.m2532.check models[3]! input6=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input7 : Chunk := ⟨339,
      wordBlock 18 60 0xd6d70d61636e715816cc2c73171cddc73aa1d9c20b6362de48b90236e9132664d9d958465807568405b5933280cd2073b61d45675710d82b76280d9214d4065593158065b5b33691d8c8b669539034e78c39e34eb0a3ae28eb9a3ae715771571515d515983750b1d5d53670a2d0b8d7943ac693d61d8c0b668dd9d30b4062ec88e4054e0193d69 ++
      wordBlock 18 3 0xed2a56971602d⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : BetaIrreducible11Modes.m2532.check models[3]! input7=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input8 : Chunk := ⟨340,
      wordBlock 18 60 0x4f09556565a50f3aa1d4ccb57322d8d8b7922f6a8d7923644cda1b39400e7923a07532664d9d93b614f0b556705610158465758d69595b0b730adcd2073712ced87511bd456f5481d5c4b5881d82b76688da214b7b22e018bb202f489364e599233569d5a43632239c28e78a4e50558135654559535704f51734e11b3302d846b63025600f3322 ++
      wordBlock 18 11 0x130352c6d4e52bcc2d4e42b3b4896d6bd85ace9823a82d3951⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h8 : BetaIrreducible11Modes.m2532.check models[3]! input8=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input9 : Chunk := ⟨341,
      wordBlock 18 60 0x3a82d6943cd50736b1cddc73aa12de48e5034c0b932664e1013a665a06d6840cda273712ce2073b61d446f5481d5d33611bd8c0f6712dac6932065593168035b5b33569cec8b616c2e898e78a39e30eb0a3ae28eb9c559515813565055943571515d51575535133d4d0f5373d5ac75751d5d53670a3540cd7944f585674cd4c0cd4035600f5691 ++
      wordBlock 18 6 0x2c0d930364c1db6a89d85acba0e⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h9 : BetaIrreducible11Modes.m2532.check models[3]! input9=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input10 : Chunk := ⟨342,
      wordBlock 18 60 0xccad73485d85ad37714f0956943cca9736b1cddc4b79239400e7945b0b730adcca173300cdc4b3b61d446f60add856f6485dad70b4053600d3805559316d6ccec88d58439034e58439614e78c3ac28eb8a3ae30eb9c5595158135650d5c545754d5d54d45cf5344d5ac75754d9c28bba23ac693d61559d1681dd8a14bb225600d664c5a0175691 ++
      wordBlock 18 1 0x13035⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h10 : BetaIrreducible11Modes.m2532.check models[3]! input10=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input11 : Chunk := ⟨343,
      wordBlock 18 60 0x35e48d9133686cdb1b39400e7923ac6d36764ed853c2d4f1815670561195c645a06d69595a56d6c2d5b1933280cca173481cdc4b3b61d4c035481d5c4b6364d9217654c2dec8b8062ec81364e4f5b166485a00f3569d5a43589135610e40d39614e58c39634e70a39e2939415604d5953571515d54d4d1353744e11b63023500d38065600f3322 ++
      wordBlock 18 9 0x332b5dad2d3c255a50f3aa1d5cc8b6362de48d636⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h11 : BetaIrreducible11Modes.m2532.check models[3]! input11=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input12 : Chunk := ⟨344,
      wordBlock 18 59 0xedaadad2d36564ddc556165a50f30b1cc5c73aa12de48da1b36c6ce5004d8d936764e1016d64cd2073712ced875159d82b76b1a36c8d564c5a00d6d6c39034e60d39e30e78d3ac28eb8a3ae7139415595158135650d5c54575455d54d42c75171d5d535774d8277670a2d0b8d7943ac693d61cc2a7674c2d018bb223500ce4055600d664c⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h12 : BetaIrreducible11Modes.m2532.check models[3]! input12=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input13 : Chunk := ⟨345,
      wordBlock 18 59 0x13035cc2d73885d85ad3c255a50f3771d9c20b6362de48e7944c99936765b0b730add446f515bd4c0360add856f6280da2176b5c2e018d8033a014eb2255933369139e28e78c3ac28eb8a3ae7156545604d59435704d5c545754d5d54d45cf56b1d5d535771d9c28bba235e50eb1a4e1193d615a0773302d8c0b674c2ec893d695600f5691⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h13 : BetaIrreducible11Modes.m2532.check models[3]! input13=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input14 : Chunk := ⟨346,
      wordBlock 18 60 0x3902ce9853a82ceb0b4e5453c25cd5073aa1d44cb55412c6a8b9023644cdba43940ce9023ac6d32664e9993b614f0b5507454911595b5a101695b5b0b730adce2073b61d446f515cd520760add8c0f6364da46b6b4c2f488d1b43a01538055a9333569d6244ba263ae3158135650559435654559535704d5d53d45cf609d3540f53035600d6805 ++
      wordBlock 18 20 0x2c6d4e52bcc2d4b0362f648e42b3b64930764c9db5489d6a276489d95276a892e0155a4c5b5af3891d85acb528⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h14 : BetaIrreducible11Modes.m2532.check models[3]! input14=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input15 : Chunk := ⟨347,
      wordBlock 18 60 0x5714336b1cddc755442de48bdaa3686cdb1b39e50ea1b4c0b932664e999503355d256c2d5b5933285cda273712ced87511bd92176b1a2d014b7b236c8d32065480d564c588173691cec8b616c2e898d58439034e58439614e78a39e30eb0a3ae28eb9a559515c54575455d54d44cf5344d5ac75751d5d53670a4f587615cd8a17674c2ec89664c ++
      wordBlock 18 7 0xed2a4c0d93076cd217616b36e70ea0b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h15 : BetaIrreducible11Modes.m2532.check models[3]! input15=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input16 : Chunk := ⟨348,
      wordBlock 18 60 0xcc5c732a5d8264b6362e408d9033644ce5003a40936764f0b53c604f1915244559d9574959d25695b5b0b56c64ccd933481ce40b511bd456f5300d82b7615bda40b691a2f488d8034c5a5364e4e0156d6cccc833691d9a54d58439034e58c39634e78d5604d59435654d5c5457551660dcc4ab5133d45cf5344d5dc763442d0195803cc5a75691 ++
      wordBlock 18 10 0x2f648bda54c1d8ed225b5af616b4ddc53c255a50f30b1⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h16 : BetaIrreducible11Modes.m2532.check models[3]! input16=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input17 : Chunk := ⟨349,
      wordBlock 18 60 0x5595958165615966155a97330b1cc5c763432d8d8b7122de48bba435c48db1b39e48eb1b4c9993a66541d1567655d255846580756b5ccd207515cd4a0360add846f6485346d0d40636c8d31695601b3691d85b363222e898e40d39614e58d39c28e78a3ae31575155dc5660dd42c75133d4d1353732d0b93846cc2a73302d4c0f63024e01b5691 ++
      wordBlock 18 6 0x585ad602dd85acdb9c4ddc55616⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h17 : BetaIrreducible11Modes.m2532.check models[3]! input17=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

theorem span2532 : BetaIrreducible11Modes.m2532.Ranked models[3]! BetaPrefixes.p331 118 136 :=
  (((((ModeRow.Ranked.leaf (j:=118) (ids:=BetaPrefixes.p331) input0 (by decide +kernel) h0).append (ModeRow.Ranked.leaf (j:=119) (ids:=BetaPrefixes.p331) input1 (by decide +kernel) h1)).append ((ModeRow.Ranked.leaf (j:=120) (ids:=BetaPrefixes.p331) input2 (by decide +kernel) h2).append (ModeRow.Ranked.leaf (j:=121) (ids:=BetaPrefixes.p331) input3 (by decide +kernel) h3))).append (((ModeRow.Ranked.leaf (j:=122) (ids:=BetaPrefixes.p331) input4 (by decide +kernel) h4).append (ModeRow.Ranked.leaf (j:=123) (ids:=BetaPrefixes.p331) input5 (by decide +kernel) h5)).append ((ModeRow.Ranked.leaf (j:=124) (ids:=BetaPrefixes.p331) input6 (by decide +kernel) h6).append ((ModeRow.Ranked.leaf (j:=125) (ids:=BetaPrefixes.p331) input7 (by decide +kernel) h7).append (ModeRow.Ranked.leaf (j:=126) (ids:=BetaPrefixes.p331) input8 (by decide +kernel) h8))))).append ((((ModeRow.Ranked.leaf (j:=127) (ids:=BetaPrefixes.p331) input9 (by decide +kernel) h9).append (ModeRow.Ranked.leaf (j:=128) (ids:=BetaPrefixes.p331) input10 (by decide +kernel) h10)).append ((ModeRow.Ranked.leaf (j:=129) (ids:=BetaPrefixes.p331) input11 (by decide +kernel) h11).append (ModeRow.Ranked.leaf (j:=130) (ids:=BetaPrefixes.p331) input12 (by decide +kernel) h12))).append (((ModeRow.Ranked.leaf (j:=131) (ids:=BetaPrefixes.p331) input13 (by decide +kernel) h13).append (ModeRow.Ranked.leaf (j:=132) (ids:=BetaPrefixes.p331) input14 (by decide +kernel) h14)).append ((ModeRow.Ranked.leaf (j:=133) (ids:=BetaPrefixes.p331) input15 (by decide +kernel) h15).append ((ModeRow.Ranked.leaf (j:=134) (ids:=BetaPrefixes.p331) input16 (by decide +kernel) h16).append (ModeRow.Ranked.leaf (j:=135) (ids:=BetaPrefixes.p331) input17 (by decide +kernel) h17))))))


end Seven.GateBits.BetaIrreducible11Rows15
