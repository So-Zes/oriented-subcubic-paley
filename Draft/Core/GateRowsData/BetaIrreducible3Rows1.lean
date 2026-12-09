module

public import Draft.Core.GateRowsData.Suffix211111
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.BetaIrreducible3Modes
public import Draft.Core.GateRowsData.BetaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.BetaIrreducible3Rows1

def input0 : Chunk := ⟨17,
      wordBlock 18 60 0x1650c59531656c5d9418d1063a419614658d196b466ca1a30868ca1a348695b1a60869921ad306b5c8c0ba32268c8ba32808cb1a32e68cbda3a818ea863ae18f0b63cad8f34a503394a0252f695b465a1b96a265ad198a0266ca9a86e6c2d9b2166c8d9b2b6b066ac1bab0eead102b902af192d076b444ed11bb640edd12b9b2ae902bb192ed02 ++
      wordBlock 18 41 0x35850d69452c614d705b5c8f0963c858f296501b94b1a56d69684e602d9823660adad3c6b676b5b5ad6f6b646ee702b9c2ae8cabb4a832c60cbd835410d58439820e64839aa0ed84534414d90538414e5054c915504554915b4456f1⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : BetaIrreducible3Modes.m2547.check models[3]! input0=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

def input1 : Chunk := ⟨21,
      wordBlock 18 60 0x79235e8407a201e9827a649e99a7a971ea64ac19ab06eac3bab0f6ac91ab266ad102b4c1ad326b4e9ad402b902af38abceaaf40abd2ab446ed244b49d2d440b5326d4f1b5402d6f1b644edc54b846ee4c9b9b2ae902bb32aed02cca033681cdd873b61d444f5133d456f5173d4c035481d5a2756b1d640f5913d823760add8d736364d92176902 ++
      wordBlock 18 53 0x1bc85b591b6b036c9d9bda576971e4ad796b5e9aa7b6b6b276acbdab4e1b5b5ad6f6b646eec5cbb4ab3561cda8736b1ce44b5310d646f5953d656f5b5cd6d8f64adda56f6b4bdad6db0766c919b2666d205b4a96e649b9aa6ea85d24476101d99276911da8976e51dba477651e08d78675e1ad78911e485⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : BetaIrreducible3Modes.m2547.check models[3]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

def input2 : Chunk := ⟨22,
      wordBlock 18 60 0x18d9063a419524658d196b466ca1a30868ca1a56c699a1ad306b5c8c0ba32268c8ba32368ca0232c68cb9a34a98ea063a898ea863ae18f0b63cad8f38a503394a025a1b96a265ac996b466485992366a1b9b0b66c8d9b2b730adccd933681cda273712ce40b5113d456f5280d4d135364d52075689d5ac75903d644f608dd8d936485d9a276702 ++
      wordBlock 18 51 0x535c16e5069438c3da3af18f0963ca594b1a52d695b5a5a0b9684e5a23990766a0b9b0566c9d9b2973500cda8736b1cddc7514bd6c0f5b5cd6d93614bd92b76918dad2c32c60cb9832f60d30434c90d50435610d6b438d20e60839aa14bd8534414e1053941530459431654c595b166485d94⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : BetaIrreducible3Modes.m2547.check models[3]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

def input3 : Chunk := ⟨24,
      wordBlock 18 60 0x39634e5ad39c08e70a39e28e9023a86ceb1b3ae70eba44c91932664d8b936364d91936764e1013b614f0b53c64540cd5244558d9574955d4558135606d58335610159435654d5c44571515d54580756b4c5b19330adccd933481cd2a73681cdd873902ced875113d446f5133d456f5344d4dd35481d640f608dd82b7611bd8d936689d9c2b6902 ++
      wordBlock 18 50 0x2c695680b2c0d8b5a52e6a8bda53a608ea0b3ac0cedad4c19930764c8b932364c9d93c25580b56c0d5b1b33561cea073aa1d452f5163d4d535489d6a27614bd92276549daa276b4b2d8d8b7022de48b9022f688d9033644cda1b36c4cdb1b36e50dba437650e01d39034e42d39400e585⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : BetaIrreducible3Modes.m2547.check models[3]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

def input4 : Chunk := ⟨0,
      wordBlock 18 60 0x2ae90c488312a0c50031420c5ad318d8c6ca31c48c73231e48ca0b328cccb0b32c6ccb4b458591656459d9181b46101185846441195b470b51c54471911d5449d2528584a1c12c1d4b1912da5518d946ca51bc94749520ad48405256d4daa8487a12d684bda1a1b8734a1d94876b2226088a0222a088bda2a1b8ab262ca58b2b6427092a264b4b ++
      wordBlock 18 51 0x97a2268cd262e4b5324ad19307497aa29034a48d29420a58d2ad70ab642ae70c6f1459b91daa4b57146c951bc547715204d48505244d49538489a126684a8212e6873aa1d92876aa22988ad922c9d92bc494a8254a0962e25c48979226e90a41d290d4a51829694a5ad29bc4ab1b2ad64ab61⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : BetaIrreducible3Modes.m1089.check models[3]! input4=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

def input5 : Chunk := ⟨1,
      wordBlock 18 60 0x51b294749520cd48405252d495b530b54daa64179906e641d991ad662019898662a19992669719b5c66e719ba468075a035681d9a09d68675a1a5686b5a8586a1c1a8806a991aa896aa85c03372101c870722a1ca8972d2e901ea41ba9076a43ba94a8a54629528a71929cd2a744a9d94a8076a076a846ea518ab696c033b03dac12bb04cec4c9 ++
      wordBlock 18 47 0x1162647689ab4c6ae31cb13a768aa40d51b25480b5204d48505254d4d926644da08d6a221c1737244e9066a5182a1a5a9422c113b1236c4e9b32b6cd02b34291616458b916364595916d6461411910464611d644765126f149d2527714a461295b4b0952c2d4b5912da5⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : BetaIrreducible3Modes.m1089.check models[3]! input5=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

def input6 : Chunk := ⟨3,
      wordBlock 18 60 0x1234848f21252c495b126aa121e848ba123684a021a1b86d721cad8734a1d94888da2260889c222808aa662ae18b0762c258b2962cad909c2428090ac24a0b928ce4a899334a902ea417a906ea41da90eea446e9440a52a29518a54a29c54a71929cd2a744aa01da81daa11ba9462ac64ab696c02bb01dac11bb04aec133b11c2c488b12a2c4c9 ++
      wordBlock 18 53 0x22c0d9284e4ad1a9034126609634259d113c449131254c49731266a122684a8212e6873aa1d928ad722ba48b2362c9d8b5929066a50b69460a817aa09da8676a41da9162a48db044c139404eb014a8056b419100656c1992089c022f608d9023a4093c425490969425ad0a56c42701122044a8116b448ca⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : BetaIrreducible3Modes.m1089.check models[3]! input6=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

def input7 : Chunk := ⟨7,
      wordBlock 18 60 0x700cdc076702b5c1ad72101c87072201c8a872a25cb4ba407a902ea435a90eea43da911ba510294a8a54629528a734a9d12a76529daca8076a0f6a9102a460a91c2a4c9a9462ada5b00aec033b046ec12bb1102c468b1326c500b332acceac407b102ec4a031310c5b5b201dc80d720adc8a0322b0c8d932771d00cf414bd0aa34689d1bcb4712 ++
      wordBlock 18 48 0x6ad31c95372c4e9da2a9036ac8dc489b1666d1b47475164199a08d6a221ab9ca419a9460a76aaa41db044ec48dc48bb1266c82372636c99db4113d0c4346d2d1bc74702d1dc5906e661419898666499b5c66e719ba468675a8406a161a8706a261aa646aa65ab596ad85aba4⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : BetaIrreducible3Modes.m1089.check models[3]! input7=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

theorem span2547 : BetaIrreducible3Modes.m2547.Ranked models[3]! BetaPrefixes.p33 8 12 :=
  (((ModeRow.Ranked.leaf (j:=8) (ids:=BetaPrefixes.p33) input0 (by decide +kernel) h0).append (ModeRow.Ranked.leaf (j:=9) (ids:=BetaPrefixes.p33) input1 (by decide +kernel) h1)).append ((ModeRow.Ranked.leaf (j:=10) (ids:=BetaPrefixes.p33) input2 (by decide +kernel) h2).append (ModeRow.Ranked.leaf (j:=11) (ids:=BetaPrefixes.p33) input3 (by decide +kernel) h3)))

theorem span1089 : BetaIrreducible3Modes.m1089.Ranked models[3]! BetaPrefixes.p33 0 4 :=
  (((ModeRow.Ranked.leaf (j:=0) (ids:=BetaPrefixes.p33) input4 (by decide +kernel) h4).append (ModeRow.Ranked.leaf (j:=1) (ids:=BetaPrefixes.p33) input5 (by decide +kernel) h5)).append ((ModeRow.Ranked.leaf (j:=2) (ids:=BetaPrefixes.p33) input6 (by decide +kernel) h6).append (ModeRow.Ranked.leaf (j:=3) (ids:=BetaPrefixes.p33) input7 (by decide +kernel) h7)))


end Seven.GateBits.BetaIrreducible3Rows1
