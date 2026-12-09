module

public import Draft.Core.GateRowsData.Suffix21221
public import Draft.Core.GateRowsData.Suffix32111
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.BetaIrreducible12Modes
public import Draft.Core.GateRowsData.BetaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.BetaIrreducible12Rows4

def input0 : Chunk := ⟨320,
      wordBlock 18 60 0xcd9db56d60ced732050e61454c68f0963ca594e125c5498e126ceacca9737710d11859031644e3cad8f68a5d94989126c2d9b2b66cd2d446f515bd49135274d4c03601dd82b7615b191325c90ccc833691d881434c60d3b8354114dd055441561059431654c658d1a30869828f38a5c13d4d135751d5dc7611ad9a3453b41a36a6205cc5a75691 ++
      wordBlock 18 2 0x8cad63235⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : BetaIrreducible12Modes.m1074.check models[3]! input0=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input1 : Chunk := ⟨321,
      wordBlock 18 60 0x1637a5aded85ae6a0bcdac73771d983432661532458d61921469021a46a32f68e99a524494a025a1bcc0bb3246cc99b3749d446f515cd4913615b94ed262039a9335203d85b363220cb9834ee0d50438c614d10537414e1054c119614658d8cb1a32e28e89a62c2d4ccf5343d5d47609dd9c2833a2948cf30a9ccc0b668d0d5a632069480f5691 ++
      wordBlock 18 2 0x96e73602d⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : BetaIrreducible12Modes.m1074.check models[3]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input2 : Chunk := ⟨336,
      wordBlock 18 60 0x55959678d5a30b32e6cdac73751d8d0cb4812d2a4b63635204d6d136c6cdba43a86ceb1b4d9d93da24f6a9567655b4556f155d2567495a409695b5b0b73246cc99b3364d446f515cd49135689d89136303d9a24d4064d93938054f48968dacda4760da39614e60d39e34eb8c3ae7157515704d5d5359837312ad4d0f5344d4dd3609dd4c0ce405 ++
      wordBlock 18 9 0x352c64f694b7b5d85acb5412d614bae636e70eb0b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : BetaIrreducible12Modes.m1074.check models[3]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input3 : Chunk := ⟨337,
      wordBlock 18 60 0xcc1bb30eecca9732e62d0b4b5ad2d8d8b792358d8d71035e48da1b36c6d36364d9d93c2d4f1815636559c15676571915d6459b296c2d5b1916d64cc0bb3266cca033285cdc4b511bd45735233d49135274d5c43615b2d014b7b24f5b1580659923316cd480f632235610e40d39614e70a39e295c54575535344d8d13670ad8a176302390173322 ++
      wordBlock 18 10 0x2d214d6f24dbd93da5d85acb5852eb98d61636e71678a⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : BetaIrreducible12Modes.m1074.check models[3]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input4 : Chunk := ⟨338,
      wordBlock 18 60 0x4ddc538c14f09558c159e356c255b1b332a5cdac737712d204bb613686cdb1b3940cea1b3ac6d36364d9d937494f19156765606d58d15765167495a56d6c645b5933300ccd935244d49d35300d5b4760add9a24bb2035a45364e4f5b16803cda44d58439630e60d39e3557715604d59435654d5c542d0b8d503d8a17668d2d018e405cc5a75691 ++
      wordBlock 18 7 0x350de3ad2d56d6d5b5b364e2d614bae1⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : BetaIrreducible12Modes.m1074.check models[3]! input4=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input5 : Chunk := ⟨339,
      wordBlock 18 60 0x5617b5246d5b58b5852eb84db9c4f385581659e3568c25a60b32c6ccb9b36b1cddc762c22d204b636390b53636561195cd15a1033266cca035159d4c03601dd82b76300d9b28d40635a45564c5601b6322d9933669539614e60d3ac28eb8a3ae69577155dd15d5157551660dd5ac75754d9c28bba235e5138464f58730a9d9d30bb22390153806 ++
      wordBlock 18 1 0xd4c6⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : BetaIrreducible12Modes.m1074.check models[3]! input5=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input6 : Chunk := ⟨340,
      wordBlock 18 60 0x2eb84ea0b561596985cca8332c2ccb1b32e6d84ab62c22d204b4a92d8d8b7122de48bb6135204d63635c48d79236c6ce5003ac60eb1b4d9d93c2d4f6893daa5611958d159b2968405a5656c2dcc2b73246d446f515bd5c4360add8a0366ca2dec8e403599235690d8c88e70a39e2939415754f5173d9c28d503ccc08d4034e01958035a0173322 ++
      wordBlock 18 9 0xea993aa20ea894f69558d6d491b56f23ab64baa1⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : BetaIrreducible12Modes.m1074.check models[3]! input6=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input7 : Chunk := ⟨341,
      wordBlock 18 60 0x2eb98ea0b4e3053ce159e2b32c6ccb9b36b1cddc763432d204db1b39400e5033ab2938404f6a966ca5a06d6840cc0bb3246cc99b3689cdc4b3749d446f5244d5d336303d8d9366cad9c48d6913ab69564c5a00d6d6cd85b3664c2e898eb8c3ae68eb9c4e5055813571515d51575535333d4d1357543540cd7944f585674c3500cd7b45600f5691 ++
      wordBlock 18 6 0x5b3ab612b390af3276d85acb4c1⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : BetaIrreducible12Modes.m1074.check models[3]! input7=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input8 : Chunk := ⟨342,
      wordBlock 18 60 0x4f694b5852eb84db9c4ddc53c254f38732a5cdac73771d5953612a4f6a966ca5b0b73285d446f5300d59d360add891366ca2d014b7b235a45564cccc83369135610e40d39610e5853ac28eb8a3ae30eb9a3ae71577155dd159435704d5c545754f312ad4d135754d5dc7609dd9c28bba24f5855674d846b62852ec88e4054f5a558035a0175691 ++
      wordBlock 18 1 0x13985⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h8 : BetaIrreducible12Modes.m1074.check models[3]! input8=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input9 : Chunk := ⟨343,
      wordBlock 18 60 0x2eb84db0b59e2b32a5ccb98b4812d2a4b5ad2d8d8b7122de48bb61358d8da1b39c48eb183ac6d36364d9d93c2d4f18156705606d58d15765166ca5a56d6c2d5b1916d64cca173364d49135280d5c4b6300d8d9366ca2d014b7b24d9393d6c5a00f5690d8c88d58439034e58d39c28e78a5604d59415650d595357153670a4e11b6285390173322 ++
      wordBlock 18 6 0x394acea99561793da55635b56d6⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h9 : BetaIrreducible12Modes.m1074.check models[3]! input9=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input10 : Chunk := ⟨344,
      wordBlock 18 60 0x2d614baa12eb8538c14f385678d5a50f36b1cddc756542d204da1b36c6ce42d39214e5034d8d9367655bc5581b59b29681b5a1016c64cdc4b574cd82b766cad9c49364e5a00f3691d9930e60d3ae28eb8c3ae71577155dd159415650d5c54575455d54d5ac7670a2d0b8bba235e50eb1a4f5855674cc2a4b4062ec88d40335ed13d695600f5691 ++
      wordBlock 18 2 0xd4378b4c6⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h10 : BetaIrreducible12Modes.m1074.check models[3]! input10=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input11 : Chunk := ⟨345,
      wordBlock 18 60 0xd5b596d6bd85acbaa12eb84d6164f38569435a61732c6ccb9b36b1d595362c22d8d8e7943ab2936364f6a9567056101584659b296c2dcc2b73266cca03511bd456f5300d5d33615bd9b2b671235a44eada559316d6cd9930eb8a3ae30eb9c5650d5c13571515d54d44cf670a2ee88d7944e1193d6159d333302d846b6302d9d3138065600d6805 ++
      wordBlock 18 3 0xb6b1d4b193da5⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h11 : BetaIrreducible12Modes.m1074.check models[3]! input11=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input12 : Chunk := ⟨346,
      wordBlock 18 60 0x4e30539514f0953ce25614168c25a60b306ecc3ab30eeccb1b5132d84ab63432d204b4a92ed84bba435204db1b39400eb183ac6ceb4c4e1013da2563455d635b0b7302ecc2b73246cc99b3364d446f515cd49135274d82b76303d8d9138054f48968dad8368ba263ae313941565455c135754f5344d4dcf609dd8d10d503d4c0f611a3500d6805 ++
      wordBlock 18 23 0x139855b3ab52c6d81b13da55b6956dadcc8db3276ccbdb63633ab656d6bd85acb4c12eb84bae635304da0b36e30db9c3a82ceb0b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h12 : BetaIrreducible12Modes.m1074.check models[3]! input12=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input13 : Chunk := ⟨347,
      wordBlock 18 60 0x2eb98db9c4ddc53c254f385678acca9732c6ccb9b36b1d5950b7923686cdb1b4f1813daa59b296c2dcc0bb3246cca033712cdd27511bd4913611bd8c0f67122d014d69136c8ceada559333691d480f616cd9930ba2635610e40d39614eb0a3ae28eb8c55dc55774571515d51575535343d4d135754d9c293d61d4c0f628535ed0e405599335691 ++
      wordBlock 18 2 0xd85acb585⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h13 : BetaIrreducible12Modes.m1074.check models[3]! input13=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input14 : Chunk := ⟨348,
      wordBlock 18 60 0x3585937714f389678d5a3096985cca9736b1cddc7612a2d204e50039a34e7954d9d93c604f6893daa559d956d15656d5d945a409695b5b0b56c645b593511bd456f5244d49d35689d5b476244d9d24d6914d93938054f4893d6cccc83369135610e60d39e3559435704d5d53598375344d4dd356b1d8d10b42ed846b668d2d018e4055600f3169 ++
      wordBlock 18 8 0x55b5b56d62ded7364ed85acb4c62d504b585⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h14 : BetaIrreducible12Modes.m1074.check models[3]! input14=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input15 : Chunk := ⟨349,
      wordBlock 18 60 0x2eb98db9c4ddc5581656159678d5a3096982cc1bb32c6cdac73771d8d0cb4812d6b4b7122de48bba4358d8db1b390b4e6ca3ac6d3676559d9584059d273246cc99b511bd45735244d5c4b60add856f6364d9a2766ca2dec8d40635a44db234d93958065a36b3691d9a54ba2639614e60d39e35575155dc75344d8277670a4e118e4054e01b3322 ++
      wordBlock 18 5 0x352c635b5958d62d504b585⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h15 : BetaIrreducible12Modes.m1074.check models[3]! input15=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input16 : Chunk := ⟨0,
      wordBlock 18 60 0x2b688c5ac509d14648519d1474c8437a14a9872421ca9873449528256b497122686c9b1b26e70a6362a86cab1b2ae90c42d31420c528318d8c70a31e28cb0b4585916564606d1850461611c2d4715127714a06d28584a56d2d64519d94749530b61a1b872b61cd2888da22b08a86e2aa18b29642b090bda4a8931ed11d698ab68cb8c45d462ce2 ++
      wordBlock 18 50 0x304acc133489da44ad286c8c1b4445a5416c8436620da31631195188b8a2ade250b8991026c60a01d2a460c42b44079181e48981281d500cd4270852a22035888d6402b908ce4488930ae4ca82ae70c40d31634c60e4604d1953470561cea8889a22e68a88ca1b52a468ab1a2ac80aba2⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h16 : BetaIrreducible12Modes.m2370.check models[3]! input16=true := by
  apply ModeRow.check_shared (columns := Suffix21221.fits)
  all_goals decide +kernel

def input17 : Chunk := ⟨1,
      wordBlock 18 60 0xa83caa11aa9bcaad20b01d2c27445959181b4656d1c5447551263649dc5281b4a161295b4b0952c64518d94749530b591ad661419858662619992669719b9c681d9a09d6a161aa646aa65aaa16ae91c076706b6905ea41ba9468a71529c6ca734ac0f6b04aec133b11a2c4c9b14a11d6966245c1b470ed2a0da45d45464e6a669cb8ca837aace2 ++
      wordBlock 18 55 0x1423351835a3a268ed6a2f24ad6d2b634b58d4a0b656b5c48d712b5c5ad72e29cdada51baa266a8bdac50bb14aec6f6b1c29a3b2a6366a3226ae6aa732b01b2c64e4607926354ad852d616a981ada5a5b5a9d10a9bc6ac604654d1c156817aa133465651b59505ad467452d314d6b652a5aba2706ca96d1a7346a0d9⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h17 : BetaIrreducible12Modes.m2370.check models[3]! input17=true := by
  apply ModeRow.check_shared (columns := Suffix21221.fits)
  all_goals decide +kernel

def input18 : Chunk := ⟨3,
      wordBlock 18 60 0x11530456b11ec84b4c8437a1c90872a622f289bca96d1a83caa320056b4199208bd8236408e90295b10bd844c91152445ad8686e1c2d8734a22a088ac22a998aa862ae18b296423690ac24a0b92a26905ea41ba911ba71529c6ca734a9d12a81daa0f6a846eac64b03dac12bb14a2cceab34a81ad908ec8456c85a462adaa436415690a36843b4 ++
      wordBlock 18 40 0x902b69d13a81d2c50bb1cc847b4b1932a732ab48ec06c063582b611152e101e840ba16d6880d6223589bc6402b900ce46ca930ae96d6a6442a6f1aa462c6ca08b9a22268a88ea133b01bac0ee05b4418de06d6423a208ed426f2⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h18 : BetaIrreducible12Modes.m2370.check models[3]! input18=true := by
  apply ModeRow.check_shared (columns := Suffix21221.fits)
  all_goals decide +kernel

def input19 : Chunk := ⟨7,
      wordBlock 18 60 0xca46b474c641b99850661619992669719b9c681d9a09d682d5a8586a261aa64701da905ea41ba90eea446e9468a54a29c6ca744aa11bb04cec4c9b14a2cceab34ab10adc456f1712c827720b5c856f2330c9ac72771d04af4133d0ac34689686c9c1b470ed2a0daaa36b1169c55a59a9972e32ace2c5d47273266241a1b5a437ac448c8c82ad22 ++
      wordBlock 18 56 0x656b59856661799a5e676b5a2666a275c5ad736b6946ea744ea266a89daa2f6a9bdac2f6b142ec52bb1bdacd2bc644f191bc656f1b5bc8a9722b5ca46f2b63d0ccf4373d123744ad68ec9c44ca6366a322c6247456c67652ac60b1b2b1918cad874b4b652a5aba2706b1ca48736b29cd1a9bcaad20b01d31890c6d67211a⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h19 : BetaIrreducible12Modes.m2370.check models[3]! input19=true := by
  apply ModeRow.check_shared (columns := Suffix21221.fits)
  all_goals decide +kernel

def input20 : Chunk := ⟨8,
      wordBlock 18 60 0x8437a16d186b7a1c9088bca26f2c42a71159c45b31890c846b474c056b4195b0664822f608d9042f6113244549116b61a1b872b61cd2888da22a088ac22a1b8aa862ae18b0962ca5908da4c2d932b7209dc856f22a0c8ac32330c9dc7412bd04cf4330d1a27470ad1ccb474908ec84d6c85a462adac55a723228b38b116b8ab6428da10ed31691 ++
      wordBlock 18 48 0x850bb454c8aa8240f6918db26b5d0ccc2ada11ed32b22d15b04b8cc8c8f477405b581b5c076502b611152c4b4b85b5a1a1e888d646ca92b2a4c2bc64631b5cd12234688d2d2c458d8889a22e68a88f109dc84cf40b5055b018d106378195908ed42ad90b688454c115ac45ac⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h20 : BetaIrreducible12Modes.m2370.check models[3]! input20=true := by
  apply ModeRow.check_shared (columns := Suffix21221.fits)
  all_goals decide +kernel

def input21 : Chunk := ⟨10,
      wordBlock 18 60 0xc52a7211aca46b474cd2d30942d254a095ad25c4897922686c9b1b26e70aa1b2ac6caba4310b4c508314a0c5ad318d8c70a31e28cb0b4606d185046161195b470b51c54498d9267649dc5281b4a56d2c644b5914749530b7111bc827720b5c8a8326b1c9dc7412bd0ac347322b488c7b4475a54a4cc8c8b416c2ac8d17515193b116bc5d472320 ++
      wordBlock 18 55 0x9995260792226461792076489992276501db14adc8a9722b5caa874333d12a7468dd2a24c1b4505b31891cac88c7b5c6a672132d15a4901e26878ada5310ad102e46079281d4a5654033c6d734488d2d2caa232ae71195347055460ec4274a1b52ac68ab202ae88c5ac46565416b509d14648519d310a9c4567116c⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h21 : BetaIrreducible12Modes.m2370.check models[3]! input21=true := by
  apply ModeRow.check_shared (columns := Suffix21221.fits)
  all_goals decide +kernel

def input22 : Chunk := ⟨14,
      wordBlock 18 60 0x9ab38b42d2d400bba435400e40d39400e58539634e70a39e28eb1b3ae30eb9c4e101567655d4557715610159435654d5c545755167495a06d68408c89a32808cb1a32e68ea863cad8f38a3cea94a025cd298a00b803346d4d7b539019316b4f5ad58055881a60de9ab78b40535ec8e60e4f5b15c155a00e3a239481a6ad92ec8d664e972566206 ++
      wordBlock 18 24 0x2d4a1685894ac0b42b358d4d79535ed0e01e3a87938064f0ad3d63540d568055a07a302b8f0ae50359480e523595a465c919807a6405⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h22 : BetaIrreducible12Modes.m2370.check models[3]! input22=true := by
  apply ModeRow.check_shared (columns := Suffix21221.fits)
  all_goals decide +kernel

def input23 : Chunk := ⟨15,
      wordBlock 18 60 0x5a0796a4c746d1d48576245e246ad40ee0dab891ae446b9132e4ce4e1013c2d4f591567655d4557715654d5d5459d25681b5a101b06e6c2b5b8806e609ba646ee91d84076649e19d7a101e99a7a971ea897ae31eb9cac3bab4c1ad3a6bce2af3aad076b44ced4c1b5402dcd2b9325316b56015620676256bd235705568037817ab12b59939d1b5 ++
      wordBlock 18 25 0x1d48054815d3b579122b3206c919ba6679236b266b49d2d6f15585958505a162b468ad4a2bc6cb9306e5084e0193b634f0ad3d634f5a55635⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h23 : BetaIrreducible12Modes.m2370.check models[3]! input23=true := by
  apply ModeRow.check_shared (columns := Suffix21221.fits)
  all_goals decide +kernel

theorem span1074 : BetaIrreducible12Modes.m1074.Ranked models[3]! BetaPrefixes.p331 120 136 :=
  (((((ModeRow.Ranked.leaf (j:=120) (ids:=BetaPrefixes.p331) input0 (by decide +kernel) h0).append (ModeRow.Ranked.leaf (j:=121) (ids:=BetaPrefixes.p331) input1 (by decide +kernel) h1)).append ((ModeRow.Ranked.leaf (j:=122) (ids:=BetaPrefixes.p331) input2 (by decide +kernel) h2).append (ModeRow.Ranked.leaf (j:=123) (ids:=BetaPrefixes.p331) input3 (by decide +kernel) h3))).append (((ModeRow.Ranked.leaf (j:=124) (ids:=BetaPrefixes.p331) input4 (by decide +kernel) h4).append (ModeRow.Ranked.leaf (j:=125) (ids:=BetaPrefixes.p331) input5 (by decide +kernel) h5)).append ((ModeRow.Ranked.leaf (j:=126) (ids:=BetaPrefixes.p331) input6 (by decide +kernel) h6).append (ModeRow.Ranked.leaf (j:=127) (ids:=BetaPrefixes.p331) input7 (by decide +kernel) h7)))).append ((((ModeRow.Ranked.leaf (j:=128) (ids:=BetaPrefixes.p331) input8 (by decide +kernel) h8).append (ModeRow.Ranked.leaf (j:=129) (ids:=BetaPrefixes.p331) input9 (by decide +kernel) h9)).append ((ModeRow.Ranked.leaf (j:=130) (ids:=BetaPrefixes.p331) input10 (by decide +kernel) h10).append (ModeRow.Ranked.leaf (j:=131) (ids:=BetaPrefixes.p331) input11 (by decide +kernel) h11))).append (((ModeRow.Ranked.leaf (j:=132) (ids:=BetaPrefixes.p331) input12 (by decide +kernel) h12).append (ModeRow.Ranked.leaf (j:=133) (ids:=BetaPrefixes.p331) input13 (by decide +kernel) h13)).append ((ModeRow.Ranked.leaf (j:=134) (ids:=BetaPrefixes.p331) input14 (by decide +kernel) h14).append (ModeRow.Ranked.leaf (j:=135) (ids:=BetaPrefixes.p331) input15 (by decide +kernel) h15)))))

theorem span2370 : BetaIrreducible12Modes.m2370.Ranked models[3]! BetaPrefixes.p33 0 8 :=
  ((((ModeRow.Ranked.leaf (j:=0) (ids:=BetaPrefixes.p33) input16 (by decide +kernel) h16).append (ModeRow.Ranked.leaf (j:=1) (ids:=BetaPrefixes.p33) input17 (by decide +kernel) h17)).append ((ModeRow.Ranked.leaf (j:=2) (ids:=BetaPrefixes.p33) input18 (by decide +kernel) h18).append (ModeRow.Ranked.leaf (j:=3) (ids:=BetaPrefixes.p33) input19 (by decide +kernel) h19))).append (((ModeRow.Ranked.leaf (j:=4) (ids:=BetaPrefixes.p33) input20 (by decide +kernel) h20).append (ModeRow.Ranked.leaf (j:=5) (ids:=BetaPrefixes.p33) input21 (by decide +kernel) h21)).append ((ModeRow.Ranked.leaf (j:=6) (ids:=BetaPrefixes.p33) input22 (by decide +kernel) h22).append (ModeRow.Ranked.leaf (j:=7) (ids:=BetaPrefixes.p33) input23 (by decide +kernel) h23))))


end Seven.GateBits.BetaIrreducible12Rows4
