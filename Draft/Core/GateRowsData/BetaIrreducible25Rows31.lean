module

public import Draft.Core.GateRowsData.Suffix311111
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.BetaIrreducible25Modes
public import Draft.Core.GateRowsData.BetaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.BetaIrreducible25Rows31

def input0 : Chunk := ⟨344,
      wordBlock 18 60 0x2ee88d5003540cd63635e50d9033644cda3136c4cdb1936c6cdba437650e42d39e48eb1b3ae91302e4d8d9374a4dd853c294f0b53d614f59156365656d601d59d25694a5a5616c1d5b0b56d4a5b5316d62ccabb3360ccd933686cdaa736aecdc473b61d4a1b5903d8237615ad8a17648dd9d24b5012ee84d6314f589674a5a56b3286d5c47674a ++
      wordBlock 18 49 0x3555c34078dd034c0d5383156079682dcea1b5486d5530b9aa36648e5033a40ceb033b6a930364c8d9515b5652d5d5c5758d602d5a52f3161cc58b3285cd2173486d452f5313d4d735686d5d2b5b49d6d335b5bd6d8f60abd85336303d9a176885da4036b4a2d400b6362dc04b792⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : BetaIrreducible25Modes.m2542.check models[3]! input0=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input1 : Chunk := ⟨345,
      wordBlock 18 60 0x35c58d7943640cd993368ccdb1b36e4cdb9437650e50039474e5ad3a408e91a3ac68eb1b3ae9132664d99936764e0a938404e1193d614f5915672559d957495606d58405807567495a06d6b4c5b0756c2a5b0b56d4a5b5933364cdc1b3712cdc5b374aced875113d446f5300d4c1b5913d8c176749d9d30bba14e1093d6259d296842ccc1b674a ++
      wordBlock 18 47 0x13835d5570b0352d0d4dd035a0ad6949d553359162ec18bda535418d9913940ceb034c1d9501b56119602d5a5673116cc5873305d445b511ed5527574cd6d275b4cd6d73614ad85336303d95336705da40f6b49dad2b6b59dad68b5002d414b5a12de44b9022ee88d033⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : BetaIrreducible25Modes.m2542.check models[3]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input2 : Chunk := ⟨346,
      wordBlock 18 60 0x3664cda1c368ccda3436c04db1136c6cdb9339474e5ad39c08e91a3ac65302e4c919362e4d8c936764dd9938464ed853c2d549115274559d1574957111601d59d25674c5a10d69585ad316c1a5b0756c2a5b0b16c2d5b59330a9cc59b3701cdc4b3766ce40b3b61d444f5303d5c4b5913d846b6302d8c17635cda408b5013941558435a06b3366 ++
      wordBlock 18 46 0x4e0d4b4353507130355a0ad6d4bd444b554c2e404dd923764ce5033ac08eba34c1d950745456d524655911584657571682a5ad2f3305cec07515ed5d3b5b5cd82af614cd95236549d9c176748dad2cb02e2d400b5052d8d8b7aa2e408bb012ee88bda2358d0d636⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : BetaIrreducible25Modes.m2542.check models[3]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input3 : Chunk := ⟨347,
      wordBlock 18 60 0x2ee88bdaa340ccd634358d8d7923686cda1c368ccdb9136e50dba437650e5ad3a86ceba44c919362e4d9d938404e1193c654f5855073549d15674559d9574956101595b57111674959d3168435a529695b5b5296d4c5b56b30adcc59b3362ccd933761cdd8b3766ced87515bd823760add8a17635cd9214bba13a8713d625610f5284d8a13674a ++
      wordBlock 18 51 0xe42b4c1d53a46580ad6243d952cd81b360ccd99136648edaa3b6b538454e5293b665456d52465591958465652d5b4c5857166455ad2f3162cca173485d457b5480d52135549d5a13574ad5d3b5b49d6d2f5b5cd852f6362d9527654cd9a136685d9a236b4a2d684b5a82d8d8b7912de48b7aa⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : BetaIrreducible25Modes.m2542.check models[3]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input4 : Chunk := ⟨348,
      wordBlock 18 60 0x368c4da3336c0cdb1b36e4cdd9439474e5ad39c08e9023a468ea193ac6ceba44c0b936294d8a9362e4d8c536364e0a938404f0a53c644f1955274558d956745606d583357191681b5a1156c1a5b0a96c2d5b19330adcca0332aeccc0b3481cda273702ce40b5113d4a1b5681d82b7611bd8c0b6305d92376689d9a34b4295a06b3286d4a13611d ++
      wordBlock 18 53 0xb9053407936654e0c5581ecea1b5112d521b6b032e8c4d7903764ce50339ea8eb023ac0d30364c8d938294e1153c605406d601a598a966455a0a96a44ccc173881cea275484d5a1b5a81d6a335b13d8c0f6489d9a20b5052d6a0b6312d8d8b7a22e408bba22ee90bda2340ccd632358d8d79235e50d903⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : BetaIrreducible25Modes.m2542.check models[3]! input4=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input5 : Chunk := ⟨349,
      wordBlock 18 60 0x38074e42d3a408e91a3a864eb1a4d8a5362e4d8c536624d9d9374e4dd9938464f0a53c2d4f5915073549115274559c958735656d5c4458075664259d3168435a56d6b4c5b0b56c425b1896d64cc59b3364cd2073689cdc4b3716cdd9b5300d4c1b5481d5a075689d82b7611ad85736285d8c0b635cd921767022d0a4ea1c4e10958435a10b3306 ++
      wordBlock 18 59 0xb83135070db16390ad38315a0ad682d5b52cb4312e8c4bb062f448d81b36440d9123ac0930764c59938294ed913b66541d1515b559115846575715d63580b5615c5ad2f3285cd2173912cea075116d5c435910d6a275b4cd6d735b64d852f654cdaa276b4b2d400b5062d8c4b6362e408d03335400d63635c58da1b36870da31368ccda34⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : BetaIrreducible25Modes.m2542.check models[3]! input5=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input6 : Chunk := ⟨0,
      wordBlock 18 60 0x290c4a43529414a51d29694a5ad298d4a6f12a870aba3310a4c42b316acc5ad318c4c636328cccb1b32d2d162e45b59181b46079195b465791c2a470b51d5c4759126764a075295b4b0752d644b695462a518c5474e5206d482a5252e121e848b212d684bda1b5c870aa22348a86e2a1c8a8c62c1d8b696423392a264b4b2a864c632518ca1c2c ++
      wordBlock 18 60 0x88d8c941e29334a7a52ad90c48931324c68931a38c6f132b24cb9345d991912466491d12474551d92476a926344a0d546c95240949135264d49aa530a54d125352d4d92536ae126684d9a1ad686d921d9288992226688d92236688e962a638a9922b5c8ad922ccd908ae42f5928ca4ace92bc64ccd93354942e256b4962e25b58979226c6ca419 ++
      wordBlock 18 2 0x313391995⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : BetaIrreducible25Modes.m1084.check models[3]! input6=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input7 : Chunk := ⟨1,
      wordBlock 18 60 0x296b4a6362a870ab182ae90c42b31220c4c8316b4c63631bc8ca3332d2d16d64606d191046461195b465791990475911d94499d52918519c1467651b29474e520cd48735252d495b530ae121c848b2128484b5a12f68687a1ca88734a1d94888da226088a0223a08a86e2a1c908ce423690a0242f2928ce4b4b930ac95a825c591c2c4b19642f0 ++
      wordBlock 18 52 0x4b460a4c82ad8cc68831bc0c71031ea11c2b471891d1249d9929004a5792d635234149105264149a8534494d4b84982136684e82221e8899a227588d9223668a9922a888ab222b5c8ad8e2b648b0722c8d908ae424092bca4c8893340942c2546095ad258b8971225e409b1e26e90a51829680a5a5⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : BetaIrreducible25Modes.m1084.check models[3]! input7=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

theorem span2542 : BetaIrreducible25Modes.m2542.Ranked models[3]! BetaPrefixes.p331 130 136 :=
  (((ModeRow.Ranked.leaf (j:=130) (ids:=BetaPrefixes.p331) input0 (by decide +kernel) h0).append ((ModeRow.Ranked.leaf (j:=131) (ids:=BetaPrefixes.p331) input1 (by decide +kernel) h1).append (ModeRow.Ranked.leaf (j:=132) (ids:=BetaPrefixes.p331) input2 (by decide +kernel) h2))).append ((ModeRow.Ranked.leaf (j:=133) (ids:=BetaPrefixes.p331) input3 (by decide +kernel) h3).append ((ModeRow.Ranked.leaf (j:=134) (ids:=BetaPrefixes.p331) input4 (by decide +kernel) h4).append (ModeRow.Ranked.leaf (j:=135) (ids:=BetaPrefixes.p331) input5 (by decide +kernel) h5))))

theorem span1084 : BetaIrreducible25Modes.m1084.Ranked models[3]! BetaPrefixes.p331 0 2 :=
  ((ModeRow.Ranked.leaf (j:=0) (ids:=BetaPrefixes.p331) input6 (by decide +kernel) h6).append (ModeRow.Ranked.leaf (j:=1) (ids:=BetaPrefixes.p331) input7 (by decide +kernel) h7))


end Seven.GateBits.BetaIrreducible25Rows31
