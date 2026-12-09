module

public import Draft.Core.GateRowsData.Suffix22112
public import Draft.Core.GateRowsData.Suffix22121
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.BetaIrreducible4Modes
public import Draft.Core.GateRowsData.BetaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.BetaIrreducible4Rows27

def input0 : Chunk := ⟨22,
      wordBlock 18 60 0x98c026b1b9b25731adccc833691cde4b61add8e9032660cb9834810d3a435410e30839020e608527414dd053841520454c11640c59431654c62441963468c21a468699a8c89a32468ea863b618f38a3cea8f68a52749765262449ad326b5ccc99b5133d49135274d4d135374d5b47609dd9b2b670a1604c640d9a9333206d4e13678a0d5a75691 ++
      wordBlock 18 41 0x3616b0d61469438f69652c69a82e6b4b9b3ab56d6cc6d66b0b9b4ab52068cbda3cad9686e5ac99a86e6c2d9b2b73689d446f515bd5a275749d82b7628094dd25c54975526b8c9ae73306eccb1b32e60c8d8581b190b6520696b665b1b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : BetaIrreducible4Modes.m1800.check models[3]! input0=true := by
  apply ModeRow.check_shared (columns := Suffix22112.fits)
  all_goals decide +kernel

def input1 : Chunk := ⟨24,
      wordBlock 18 60 0x2e990d440359d8ea644d93938804f2b556895620168035b2b56d6cccc833691cde4b53a4d86b763a4d9e48b4812d2a4bb6135b44d6f139034e48d39614e6ca39c28e78a3ad30eb8c4e4093da24f6a956f15604d59135650d5953571515d9459b29691acc91b3266d40cf5133d49d35344d5b475751d827766ca4da44d691cc81b5384390155803 ++
      wordBlock 18 44 0xd85acdb9c4ddc53da55a50f3771d5b5b602dcc6d4d6563697136b14f29752063686cdb1b3ac6d36364d9d956365a06f3749d446f515bd8a0363642d304b4e92d504bae135d44d7714f3893cea59c2968c25a66b306ecc89b32c6ccb98b4052d100b7b2⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : BetaIrreducible4Modes.m1800.check models[3]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix22112.fits)
  all_goals decide +kernel

def input2 : Chunk := ⟨0,
      wordBlock 18 60 0x900ae403390bda4488912a24a8929420a58d5214148585254e12a084b98a1b52a440ab23505ad42608437a1488254a09b9c290b4a500296b4c500314a0c70a31cc8c78a3282d161645959184046141185847551285852101495b84a0212f688a0222b08aa862c2590ac0950826e30a40549d45285090a824ce231ec91d6c8ab64cb234593a2c95 ++
      wordBlock 18 49 0x999a48dd244e926649236491324ab8c51d461ce228674ab9c3244d1266505cd4771843ba1cea89234970a3200d12064a54d2c54890164aa124078902e25c489918280d4a9182ae90c02b300cd101e440b9201d480d522704a56d402b500cd427051d26101e840ba14a88734a2035⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : BetaIrreducible4Modes.m2772.check models[3]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix22121.fits)
  all_goals decide +kernel

def input3 : Chunk := ⟨1,
      wordBlock 18 60 0x7266aa4c1a9422a528505ad426052d8d9488706d5c448a837ac2604585916364595918504755127714a1612c2d5206d905e641b99858662019b9c682d5a8406a201aa996aa85c84072201c992a417a90eea51a29500a71b2a440a9402c12bb11a2c500b33a99448a593ac3204583927514a1412c155200d9b8ca5422cce2686d690de45939a890 ++
      wordBlock 18 49 0x12b4ca5c4ac6f14489947516660a9ce2505cd477166669a28069235ab9c70ac29ceaa8cc2c4e94b5514a23a74892270499d92c644b591402b509c1463652d2d91ad652a1a076689c1aa646ae91c0ad712a29918a734a9d12a89c2a6f1b1326c6cab1bc948135254dc85072161c982⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : BetaIrreducible4Modes.m2772.check models[3]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix22121.fits)
  all_goals decide +kernel

def input4 : Chunk := ⟨3,
      wordBlock 18 60 0x84b1a12e6a9422a52805b3818da06d3023b409b442ad90b65447b212d8e10de85b3a26d1a9b46a91004d902549096b448d21256c4992848da128084bda228088ac22a898aa862c258b2962cad90a024a0b9334a906ea43ba9440a5402a440a9402c11bb04aec133b11a2c500b34aac32004ed22c159288e4ce2a5422a4488ab6690de8b2569448 ++
      wordBlock 18 57 0x2b4c05e2a46910ad702ba491bc6c6f111306c850066682374113a6209da61029d2aaa162a900b13a6c840b240ec9138583a4ae1a74881992113244b4b8407a102e872b6201d880d6402b900ce44a892a264ac9a446e96d6a64629d12a83daa918ab192c6f204b18138409304254109614258d1230849431260a122684a8212b0⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : BetaIrreducible4Modes.m2772.check models[3]! input4=true := by
  apply ModeRow.check_shared (columns := Suffix22121.fits)
  all_goals decide +kernel

def input5 : Chunk := ⟨7,
      wordBlock 18 60 0x662619b9c68275a19d686b5a8586a201aa896aa85c84072201c992a417a906ea41da90eea43da9500a71529c64a9102a500b046ec12bb1102c500b33aacd2ac4a031300c4d93209dc82b720b5c8a032300c9ac72771d046f412bd04cf415bd05cf4280d0cc194486b2559b8c722429508b338b275166241a1b5a437b416b66931a890a51234320 ++
      wordBlock 18 43 0x1ab8ca738b495366669ab9c711a29ceaa8cc2c4e9b244f1898c8dd3248dd1dc5aa4ca748b4890652a1a2706a991aba4a734a9d12a89c2c270c64632364ca46344a8d1a27474972141c982a9306a508c4a83134465222c260ca441905e641d99840⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : BetaIrreducible4Modes.m2772.check models[3]! input5=true := by
  apply ModeRow.check_shared (columns := Suffix22121.fits)
  all_goals decide +kernel

def input6 : Chunk := ⟨8,
      wordBlock 18 60 0x84b9b12a0c4ac31330063681b4c075b023b409b442d95115a44b638437a148885b3a26d1c52231890c6d332910d2d8c12f604e9024c9096b448d21256c4992848da128088a0222a08aa262c258b0b642809282e4a1b933ab1280c4c0320b5c8a032300c8cc3411bd04af4173d0c0048da8481a2c1590a824a239338a2ad9d05ae2c95c9a474320 ++
      wordBlock 18 60 0x115072344c9420199a08dd210ee873aa248dc52031500c92372500ca2634500d1ac41b8c8583a240592b871508c5c2b4890113244b4b8407a102e852a216d6872b61cd28807620358a86e402b908da44a891b2a4ac9932b710adc446f115bc5c4b1918c856f2364ca46344a8d1a2412e604d1013840930425410963448c21250c49531260a1226 ++
      wordBlock 18 8 0xad332b4c05e284ae10ad702ba4cad7044c1⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : BetaIrreducible4Modes.m2772.check models[3]! input6=true := by
  apply ModeRow.check_shared (columns := Suffix22121.fits)
  all_goals decide +kernel

def input7 : Chunk := ⟨10,
      wordBlock 18 60 0x2a440ad95505ad42605193b116bc6d309528258589b9c26e90a42d29400c500314a0c70a31e48cb0b459d9184046141185849d2527714a10128585206d4840c4a031300c827720adc82d72300c8cc326b1d04af4133d056f4173d0a034330d1c48cd22ca2409508258389b8c29015160e4a1412c155200f2751d0a80c7b2475b3416b32c8d164e ++
      wordBlock 18 50 0x266689d2a276889d222664b2b5cd2a24ab8c3204cab9c449994173c8dd3477125e28c8034b553469124078902e25c48979226460a0352b695101e440b9201d480d526764ad852c644b591402b518db111bc52a31918cad674689d1d24a5855204d4850521614953c4a8312b0c4d10a1b5⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : BetaIrreducible4Modes.m2772.check models[3]! input7=true := by
  apply ModeRow.check_shared (columns := Suffix22121.fits)
  all_goals decide +kernel

def input8 : Chunk := ⟨14,
      wordBlock 18 60 0x5b1b16d5496a665aa196b866c159b2966ce29b3a8b4052e468bd22340acd7b2376b13b594f5b16035940ae603599bca6ad92dc48da1b36c6cdba439034e42d39634e5ad39c28e7123ae9136364d9d9374955d2558135654d595b571515c645b19232268cb9a32f68ea263aa18f34a5a899b348e1b5545ae30de39cc95c6c8ea64e7b2575b23ad9 ++
      wordBlock 18 60 0x541da30ad358393c159a88cb5853a64953645614169438ca8234c994b18b99a344aceb234c179564e58dd23c95953a660b52d6b4b902340ccd9033644ce9023ac6d302e4c9193266540cd5244549d1563658911681b5a56e302e8ca0234818d2a63c2d94bda548198076648599234b70a2dcc8b78a36c2cdb8c4d83936564dd4537715b0956c54 ++
      wordBlock 18 4 0x2c6756173943b8e11b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h8 : BetaIrreducible4Modes.m2772.check models[3]! input8=true := by
  apply ModeRow.check_shared (columns := Suffix22121.fits)
  all_goals decide +kernel

def input9 : Chunk := ⟨15,
      wordBlock 18 60 0xbb4a932064ed656035589d168035a931d3b476242b91ab89d2e6f2ba36936364d9d9575155dc558135606d59435654d595b571516c2d5b1916d646c1b9b9826ea85da6476e91e09d78675e99a7a971eb8c7ae72b076ad306b4e9af34abd2ab44ced4c1bb34aed124d9395c6c6e669ba9976931e0b5ac17ad12bb53a6ed225600ebd22575b1e1b5 ++
      wordBlock 18 60 0x5ad8db585b5b396b4bb5b593c155688dd8584f0955a1b56d31694374e11e5ad7b696b2e6adb5ae70ab9c49b09d6c676d0eeb5122e7324ed855244558d9695b6c2b5b1ad6c919b2666d205b4a9749d1e48579236b246ac99ad076b43dad244b49d2d6d1b846ee500b9b2ae9024d83936164d95937514ddc56c2576971da9976a85db8cbb38aecea⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h9 : BetaIrreducible4Modes.m2772.check models[3]! input9=true := by
  apply ModeRow.check_shared (columns := Suffix22121.fits)
  all_goals decide +kernel

theorem span1800 : BetaIrreducible4Modes.m1800.Ranked models[3]! BetaPrefixes.p33 10 12 :=
  ((ModeRow.Ranked.leaf (j:=10) (ids:=BetaPrefixes.p33) input0 (by decide +kernel) h0).append (ModeRow.Ranked.leaf (j:=11) (ids:=BetaPrefixes.p33) input1 (by decide +kernel) h1))

theorem span2772 : BetaIrreducible4Modes.m2772.Ranked models[3]! BetaPrefixes.p33 0 8 :=
  ((((ModeRow.Ranked.leaf (j:=0) (ids:=BetaPrefixes.p33) input2 (by decide +kernel) h2).append (ModeRow.Ranked.leaf (j:=1) (ids:=BetaPrefixes.p33) input3 (by decide +kernel) h3)).append ((ModeRow.Ranked.leaf (j:=2) (ids:=BetaPrefixes.p33) input4 (by decide +kernel) h4).append (ModeRow.Ranked.leaf (j:=3) (ids:=BetaPrefixes.p33) input5 (by decide +kernel) h5))).append (((ModeRow.Ranked.leaf (j:=4) (ids:=BetaPrefixes.p33) input6 (by decide +kernel) h6).append (ModeRow.Ranked.leaf (j:=5) (ids:=BetaPrefixes.p33) input7 (by decide +kernel) h7)).append ((ModeRow.Ranked.leaf (j:=6) (ids:=BetaPrefixes.p33) input8 (by decide +kernel) h8).append (ModeRow.Ranked.leaf (j:=7) (ids:=BetaPrefixes.p33) input9 (by decide +kernel) h9))))


end Seven.GateBits.BetaIrreducible4Rows27
