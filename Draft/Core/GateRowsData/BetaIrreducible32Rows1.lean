module

public import Draft.Core.GateRowsData.Suffix22211
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.BetaIrreducible32Modes
public import Draft.Core.GateRowsData.BetaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.BetaIrreducible32Rows1

def input0 : Chunk := ⟨22,
      wordBlock 18 60 0x1952069588f0b2528694bc26a199aa2f3360d4c183b63176565035952165acb99a2a66cecda2b3882ce40f3b63d5217654d0cd9033a40d6a435ad14bd058d21932464cd1a56a3286948da528094a125cd498a126a1c9aa266a8ccc2b73286ccc033306d5c476280d8c03674a0e34e3acbd457662869ab2f3304d847b6306d9d38654dd4c13668a ++
      wordBlock 18 60 0x8d8da36f18dbca36f61656232f0cd41760ab0f58857911ad2e348595bda5a1996a326c2ccd2033485cd40230f30ee8c3d6515e586acbce20f511d0d5243b610f688554915b44595b18e906b4c8cbda34819520656d195bc65a1b96b2666ca9b0b66cad9b34b3481cdc4b3749ce40b511bd456f5364d5d2764850cd8033a00d6a058d01664064c8 ++
      wordBlock 18 6 0x8c3d630358d8c6363216d645b5c⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : BetaIrreducible32Modes.m2594.check models[3]! input0=true := by
  apply ModeRow.check_shared (columns := Suffix22211.fits)
  all_goals decide +kernel

def input1 : Chunk := ⟨24,
      wordBlock 18 60 0xce20b3903ced8f5485d9534b4292d400b5012d6a4bba135400d50135c44d79135e48e5003a870eb1b4e10138424f0a93c624f5895631558d958405610d674a5a06d6840cc2b73286ccc033364ccd9b5280d4c035712d8a036284d8c036689d9d24e796d4574b4282ee8cd5054e10d3d6559d396818cc2af611ed8a1b674e559c75304d8c13668a ++
      wordBlock 18 60 0x36060edadd457b60ab4c0cd602e2d8c4da193a40d6b4b5b0a96c2ccd2033485cdc44e1ae54577554d390a15818ce20f511d2d8d8b902340ccdba437650e5ad39c48e91a4d9d9595b571915d645ad316c2dcdc4b3b61d446f5364d644f6b4c2d6a0d63235c593c655a10d6958cca133360d4a1b53062e40cdd954c0ad3a614ed8d503558079615d ++
      wordBlock 18 1 0xe1ab⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : BetaIrreducible32Modes.m2594.check models[3]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix22211.fits)
  all_goals decide +kernel

def input2 : Chunk := ⟨0,
      wordBlock 18 60 0x86d662a618b5964b4c256a0971225c58979226870aa192ac64ab1b2ae84c5a8316b4c63246561195b470b52631499d9281b4a561295b4b1912c654b5914636519c9467651d294c2a8686e1a1c870b61cac872b61cd4888da22f08a86e423690bc24a8992a2e4ac9932b4cb1c459c62caa250a495a94a06a4234250a097964a0612d65908c24acb ++
      wordBlock 18 52 0x29320a6ce526414d9584d821b6326e8d274e93354a6ca536521b6129bd8c48d313211913466414dad86d6e226688d80a68a534521a6131534cacc45e4518d388e9a2d6225b58c48831c491910471912da5889822a8992d2caba3518c5474e870aa1cd58a870a6f231a28cacb45e591d144b6894dac⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : BetaIrreducible32Modes.m1136.check models[3]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix22211.fits)
  all_goals decide +kernel

def input3 : Chunk := ⟨1,
      wordBlock 18 60 0x47451291a520619b1c6a061a91a72d3291aea50a294a9b32aacdac4606d19584656d1c2d498c526364a06d29584b591467251d254c2a642b590ae646b5999066649a0766ae91c073701d9c1ab706b5ca8972a2e911ea734a9d12a83d6a11dab192ac6566986cd14499c9281a4a5692c62519c5c1ae72a32ac62499c528184b595aa61a7452c0f3 ++
      wordBlock 18 48 0x49b394d95524419a63b3455191368079c990a9322a4cdab692c4a95345117114634d9ba1a50a69501a56a6c441b335116d64b695a9186aa25ab61700cdc99272d2e902ea510294a8a7192a4c9a9402c02bb1222cd12b36a990ab6664dc075a7456a073a847ac075b13351796⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : BetaIrreducible32Modes.m1136.check models[3]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix22211.fits)
  all_goals decide +kernel

def input4 : Chunk := ⟨3,
      wordBlock 18 60 0xb10a2cdac056a015ad06340195b0664822f008d9023a008e9029580a56c45481152445a8116b61a1b870b21c2d872b21cad87352223688bda2a1990bc242f692a2e4ac9930aa4cada447a9cd2a73529d12a81d6a076a83d6a0f6a846eac64b01cec076b13262caab345015a90634c23a60a56842f4115364234a83ceac62908c24acb932aac0f3 ++
      wordBlock 18 56 0x849824d92a42aecd1584e9a1b6109320427684a1a2da4a40ae90aea807ac48d0a20a1a6188e9a2acbb06ba22608aa262b6192d2e4cd2a407a9440a52a29c64a9326ada5b334acd120664c22f408d9844cd873562a1ca44769cd5a81cea11eb01d6c4cd04e98254d0a46a1b598a9862da2909d24b4c936b29428a52a6ada2⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : BetaIrreducible32Modes.m1136.check models[3]! input4=true := by
  apply ModeRow.check_shared (columns := Suffix22211.fits)
  all_goals decide +kernel

def input5 : Chunk := ⟨7,
      wordBlock 18 60 0xd1a3b474e660619b5968575a8186a469c88272d3291aea50a294a9a9106ada2b36b31304c5b4726f2d03cf4230d09d190ad642b99992681d5a0766a991aba16ae91c0ad706adc1ad72a25ca8ba446e9cd4a744aa076a83d6a0f6a846ea11dab196c073b01db10adc446f115ec5c5b215bc8d9340abd02b7474966986cd14c9a29ca8cab18b1711 ++
      wordBlock 18 54 0x6698ecd15c9a39c990a70b2a4c8c4d832631d0bc34632686b9a95aa43ce9429a56a72632c9d2b415dd08d342f466d719ba46a461ab597264a94a8a71929daca9326c488b334acd12b36ab102ec4d9316d6c9a2726f1c9d274033d09c34300d1bcb4712642ad9993a7356a073a847ac075b1337111dc847b2366⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : BetaIrreducible32Modes.m1136.check models[3]! input5=true := by
  apply ModeRow.check_shared (columns := Suffix22211.fits)
  all_goals decide +kernel

def input6 : Chunk := ⟨8,
      wordBlock 18 60 0x1234e123086d662a618b68a4274c99c74230056b418d006348195b06640199208bc022f608d9023a00a56042f010bd844c9116b61c2c870b61cac872b61cd488bc22a198a86e423690bc24a8b92b264c2ac446f111ec457b1712c84772360c8d934749c9a2815a90634c23a60a56842f4115361caa908d24a8cc5c46423092b2e4caac8577468a ++
      wordBlock 18 45 0x290284e98136004d984993c40af1360c899b4035d01cf46320510443048698623a68ab2f2632c99cb4234052a049928aa262da5c40bb1364c5b5b2260c9a272749d00af47120664c22f408d9844cd8a87310abc4477211ec8d9b468e04e9814a909534291a⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : BetaIrreducible32Modes.m1136.check models[3]! input6=true := by
  apply ModeRow.check_shared (columns := Suffix22211.fits)
  all_goals decide +kernel

def input7 : Chunk := ⟨10,
      wordBlock 18 60 0x45e591d1449bc9291a4b6894818536b31304c5b472671c9bcb40f3d08c34274256a0971225e489b1b298d8aa192ac64aba12ae90c5ad318c8c6364656d1c2d498c52636499d929584a56d2c644b1954636519c9474ac42bb115bc8477215bd02af4689d1d27474a32c73268a250a495a925c44ab1c519c7115dc5c44942825e5928184b597215d ++
      wordBlock 18 51 0x1499053654a48831335274ec9a3b4075d03d548d353650c48d313211990476ab1360d01cca68a31534ca8c32b3117914634f274ad08d342f425b589ba431220c792471911d64476b127494b697102ec4d9316d6c89832300c9a27402bd09c343002ae8d195a51d3b10abc847b236631a28cacb⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : BetaIrreducible32Modes.m1136.check models[3]! input7=true := by
  apply ModeRow.check_shared (columns := Suffix22211.fits)
  all_goals decide +kernel

def input8 : Chunk := ⟨14,
      wordBlock 18 60 0x2ed8cd48536c70e6ce4e40d5d9559b396d658e9863b639765662469b2a8b4292d400b5012d6b4bba12ee90d50035404d71235e44d79239400ea1c4e1013c2a4f1893c644f589563156101584359d29681a5a10168425a56e32808ca1a3c2a948d2528094a125cd297352628098a126a899ab30e7968eb2cbba335e5938434f595674e973566acb ++
      wordBlock 18 57 0xb6f636d7136f15b6b65b5b9b6a8da194d8c969038f69652469b0b0bacb3553567969759663a6390a0eacb55e5958188c8c23d6535204dba4396b4e6ca3ad3136364dd2556d15644d595b575915d945b0b632368cbda3b618f68a5a1b989126cad9b348b5052d6a0d7163a8653c65558c968435a562528694bc26a199aa2cb796⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h8 : BetaIrreducible32Modes.m1136.check models[3]! input8=true := by
  apply ModeRow.check_shared (columns := Suffix22211.fits)
  all_goals decide +kernel

def input9 : Chunk := ⟨15,
      wordBlock 18 60 0xb807aed144f0a93c624f5893d64558c5584359d29681a5a06d68425a569b0ad6c2b9b1ad6e109b8806e991bba16ee91d073741d9d84076201d9927664de8407a202b440ad402b501b5102d501b7352dd12b8476e440b9116e4c9b9336e500786bab0f34e10d3d6559d3968186e20dbba3b43d6d445b7456e11e6e209ba617a20ab441b5106dd14 ++
      wordBlock 18 46 0x76866e02bbb6b1e1abb4479d01d4e40156d655c4557915b0b1eb4baf695d15db86b95796782b9363655b45595b59b296c2d6c1d9e1ad7ad31eba4ac3dabda2bb1913c2c4f195563276641e8437aa2ebc65b932158d3574515d9559b39b90378079e15dac0aed485⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h9 : BetaIrreducible32Modes.m1136.check models[3]! input9=true := by
  apply ModeRow.check_shared (columns := Suffix22211.fits)
  all_goals decide +kernel

def input10 : Chunk := ⟨17,
      wordBlock 18 60 0x8ce9a3b63976566caaaf2aad485b7656e01ebb45033640cd9833a40d6a459921664c64cd8ca023c2a8f2b65234948da528094a125cd2973526a1c9aa266a8c9ab32b500ad406bc62af192d073b41dad0f6b5102d501b846ee11db9102e4c9b9400554d18e9a3acbac3ce52309735662869ab2ed0f5b5116d5050ce9858d319536b441b5106dd14 ++
      wordBlock 18 47 0x2d01e9b6aaedac1a10eb0f5b80b852461a10869038f6965a199b0aa6c2cb86b8388318c1a32308ee8e3d65ac1cc3902152046244949125a1b989126cd2ac3daecd2bb44833600ce8035a819320654894a1a6a199aa2ebc65b932034410e2083903151045485189186304⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h10 : BetaIrreducible32Modes.m1136.check models[3]! input10=true := by
  apply ModeRow.check_shared (columns := Suffix22211.fits)
  all_goals decide +kernel

theorem span2594 : BetaIrreducible32Modes.m2594.Ranked models[3]! BetaPrefixes.p33 10 12 :=
  ((ModeRow.Ranked.leaf (j:=10) (ids:=BetaPrefixes.p33) input0 (by decide +kernel) h0).append (ModeRow.Ranked.leaf (j:=11) (ids:=BetaPrefixes.p33) input1 (by decide +kernel) h1))

theorem span1136 : BetaIrreducible32Modes.m1136.Ranked models[3]! BetaPrefixes.p33 0 9 :=
  ((((ModeRow.Ranked.leaf (j:=0) (ids:=BetaPrefixes.p33) input2 (by decide +kernel) h2).append (ModeRow.Ranked.leaf (j:=1) (ids:=BetaPrefixes.p33) input3 (by decide +kernel) h3)).append ((ModeRow.Ranked.leaf (j:=2) (ids:=BetaPrefixes.p33) input4 (by decide +kernel) h4).append (ModeRow.Ranked.leaf (j:=3) (ids:=BetaPrefixes.p33) input5 (by decide +kernel) h5))).append (((ModeRow.Ranked.leaf (j:=4) (ids:=BetaPrefixes.p33) input6 (by decide +kernel) h6).append (ModeRow.Ranked.leaf (j:=5) (ids:=BetaPrefixes.p33) input7 (by decide +kernel) h7)).append ((ModeRow.Ranked.leaf (j:=6) (ids:=BetaPrefixes.p33) input8 (by decide +kernel) h8).append ((ModeRow.Ranked.leaf (j:=7) (ids:=BetaPrefixes.p33) input9 (by decide +kernel) h9).append (ModeRow.Ranked.leaf (j:=8) (ids:=BetaPrefixes.p33) input10 (by decide +kernel) h10)))))


end Seven.GateBits.BetaIrreducible32Rows1
