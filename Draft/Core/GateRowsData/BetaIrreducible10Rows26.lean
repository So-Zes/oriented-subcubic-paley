module

public import Draft.Core.GateRowsData.Suffix311111
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.BetaIrreducible10Modes
public import Draft.Core.GateRowsData.BetaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.BetaIrreducible10Rows26

def input0 : Chunk := ⟨348,
      wordBlock 18 60 0x396b4e78d39e54e9023a469302e4d8b936464d99936764dd253c2d4f1813c64540cd5244558d9574955d4558135650d59535656d5c44571515d5358075660d5a56d6c2d5b1916d5ccc4ab3161cca173481cda073761ce40b50b1d446f5133d456f5300d4d135374d52075681d5a2756b1d82b76159d8d736364d9a276902cc2a7611ad8a17668d ++
      wordBlock 18 50 0x588b732b52d614b5a52f448bd922f694d91b39eb4edad4c19930764c58537514f09550765585956465595957415856569435a52d6d445b52f30a1cc2c732a0cca973561ce2173912d84a8b5002d8d8b9022f6a8d03335610d6363640cd9133744cdd9438074e40d39400e58439614e58d⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : BetaIrreducible10Modes.m2550.check models[3]! input0=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input1 : Chunk := ⟨349,
      wordBlock 18 60 0x36c4cdb1b36e50dba439034e585396b4e70239e34e7953a468ea1b3ae30eb9c4c91932664d99936764dd2537614e0b95033541d1523354911567055d25575156101584658075615c59d256b5ccc5873280ccd933481cd2a73681cdc4b3761d444f511bd44cf515cd4c4f5481d5c4b60add846f614cd92176685da4093846cc2a75303d8c0b668d ++
      wordBlock 18 52 0x4c1513a76d8ca8b5a539e14e7ad3a82ceb034c1d931614c8b932364d85938164e0d9386e4e919501b54571564656059581e561595a44580b5615b5a9116b4bcc28730b1cda03514cd4c4b5b4cd6d736089d852f6549da44b6b4b2d8d8b7922de88b7aa2e408ba262ee90d63635c48da1b368ccdb03⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : BetaIrreducible10Modes.m2550.check models[3]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input2 : Chunk := ⟨0,
      wordBlock 18 60 0x8ad6e2b5c8ad922c238b2362c9d8b58e43739306c95ad25858963625b589b1b26e90a41d290b4a5a5296b4a6f12a878aba4310b4c5ad318d4ca0b328cccb0b32c6d1616458b91656459d9181b4656d1c2b4a56d2c2d4b695467651d25494b5256d4daa84b5a12f686d721cad8734a22f68a87a2c258b2962cad9286e4b4b932b4942e4a0764233 ++
      wordBlock 18 60 0x51b454982849ba1ca58768a42139354c9a3629034a58529634a68d2a8d8ab5c2ad8cab9c31324c68931b24c6f131bd8c78d32b38cb1332ccd1666459b9191a466491d12476491d95476a91dad498b5299d5183946f151dc548135240949435254e12268491212c684b9a12ee84d9213ac869921c158706e1cea876aa227488d922a648a99a2ae6 ++
      wordBlock 18 5 0x942626b98ab4c49e35280d⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : BetaIrreducible10Modes.m1092.check models[3]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input3 : Chunk := ⟨1,
      wordBlock 18 60 0x316b4c63631a20c6f231c20c70a31c40c73031e28ca0b328cccb1b32d2d1616458b91636460b9184646159185e464611c2d471411c60471b11d10475511d64498d926764b0752c254b0b52da551b294840531a212d684bda1ad6876521dac88876226088a02228588a8222f6908ae42b09282e4a1b92d2d2670519c21ca8888d6423390bca4ca8 ++
      wordBlock 18 45 0x97a24b53242139284c97aa268989a3629034a58d29c20aa362ad8cab9c466492d5c519a14c5053442122684a6212a084b9a1c9888902229d8ab9a2b5c8ad922c8d8b2764373254a096d625e489ba4290d4a50029460a5a5296b4aa1b2ae90c4a831400c528⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : BetaIrreducible10Modes.m1092.check models[3]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input4 : Chunk := ⟨3,
      wordBlock 18 60 0x318d4c68831b28c70831c40c71231cc8caca32e291616458b9182e461011846461411858463591910471511c644755127494a07928404a1612d594b591463551b294749521014daa8487a123684a0212a884bda1cd2876521dac88982228088a8222f68aa662b598b2862ca9908da427090ac24a8992b264cd2250b89710298d5181e499c14670 ++
      wordBlock 18 58 0x4b6724b712509946d151d454d5125ea89ba229034a58d29674a68d29c20aaf12ad70ab9c31bc4cac932cc91daa49835274c4b5714650519a146f151dc548505244212268499a129884a8212e6875721daa8887a2b5c8ad922d5992bc64cd1933a4979226c689b5c26e709ba429074a42d29694a5ad29bc4a7a52ad64ab61310b8c5ad⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : BetaIrreducible10Modes.m1092.check models[3]! input4=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input5 : Chunk := ⟨7,
      wordBlock 18 60 0x31400c503314acc54b316b4c63631a20c71031c48c78a3282cca3332c2d162e45b59182e46119195b471811c68474411d544a4612c254b0b52da551b2946f252101494b5256d4c688487a128084b5a12f687652221d88bda2a608aa222a898aa622aa08ab862c1d9282e4b4b256b0971026c60ab18310ad181e499c12959519c21ca8888d64ca8 ++
      wordBlock 18 35 0x97a2458992d4c8b0364a1392b4497aa29034a58d2ac20ab30313251900466492d5c519a148135254d4c508489a12e686a821c9888902236492a024af1252a09792290d4a50029694a7302ad84c433⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : BetaIrreducible10Modes.m1092.check models[3]! input5=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input6 : Chunk := ⟨8,
      wordBlock 18 60 0x310ccc488312a0c500314a0c54b316b4c63631bc8c71231e28ca0b328cccb0b32c6d162e4595917944606d185046161191046461195b471b12674499d926f149d2528584b1912d64518d54636519d946ca51d25482b520cd48405252d495b536aa1b5c8734a1d94876b22a1b8a9822a888ab862af18b2a64a1b92b264af292d2c942e298d4ab18 ++
      wordBlock 18 53 0x12d9c2509a1a3386b8a1ce2253b897aa26e88a40d29420a53029634a68d2ac20ab302ae70c53331bc51792460ad1913476a9262d49d312d5c51dc548135214149135254e1a60869921aa0873aa1d5c875921d92876aa2a708ad922d5992bc64cd125e489b1026e90a41d29400a5a5296b4ab592ad84aba4⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : BetaIrreducible10Modes.m1092.check models[3]! input6=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input7 : Chunk := ⟨10,
      wordBlock 18 60 0x254a09b1026e509b9c26e90ab592ad84aba4310ccc488312a0c50031420c5283152cca0b328cccb1b4610118504616119104656d1c2d4a0d528404a16128704b0952c2d4b695483352101494b5256d4d4b536aa123684b5a12f686b5a1b5c872b622f68aa222a998b0762c258b2b642369286e4ac9933489a1e2ac60c42b4a0752959530ae1a1e ++
      wordBlock 18 51 0x9ae64a036421392b44a48829420a5302acc0ab642ae70c4c9314cccace461a11d13476a929414a5254850521a149135250d49535264a12168489a12468499a12e684bba13ac8699a1aa0873aa1d92876561daa88992226688b9a23648a99a2c858b2762d6390dce4af19304e4c1b252a09500⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : BetaIrreducible10Modes.m1092.check models[3]! input7=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

theorem span2550 : BetaIrreducible10Modes.m2550.Ranked models[3]! BetaPrefixes.p331 134 136 :=
  ((ModeRow.Ranked.leaf (j:=134) (ids:=BetaPrefixes.p331) input0 (by decide +kernel) h0).append (ModeRow.Ranked.leaf (j:=135) (ids:=BetaPrefixes.p331) input1 (by decide +kernel) h1))

theorem span1092 : BetaIrreducible10Modes.m1092.Ranked models[3]! BetaPrefixes.p331 0 6 :=
  (((ModeRow.Ranked.leaf (j:=0) (ids:=BetaPrefixes.p331) input2 (by decide +kernel) h2).append ((ModeRow.Ranked.leaf (j:=1) (ids:=BetaPrefixes.p331) input3 (by decide +kernel) h3).append (ModeRow.Ranked.leaf (j:=2) (ids:=BetaPrefixes.p331) input4 (by decide +kernel) h4))).append ((ModeRow.Ranked.leaf (j:=3) (ids:=BetaPrefixes.p331) input5 (by decide +kernel) h5).append ((ModeRow.Ranked.leaf (j:=4) (ids:=BetaPrefixes.p331) input6 (by decide +kernel) h6).append (ModeRow.Ranked.leaf (j:=5) (ids:=BetaPrefixes.p331) input7 (by decide +kernel) h7))))


end Seven.GateBits.BetaIrreducible10Rows26
