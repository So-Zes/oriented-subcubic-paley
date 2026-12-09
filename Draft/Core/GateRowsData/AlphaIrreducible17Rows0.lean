module

public import Draft.Core.GateComputedColumn
public import Draft.Core.GateRowsData.Suffix21112
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.AlphaIrreducible17Modes
public import Draft.Core.GateRowsData.AlphaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.AlphaIrreducible17Rows0

def input0 : Chunk := ⟨0,
      wordBlock 15 60 0xa4c94bda98056c9aded6102c89591bc95b95274406900d225a56f5adeb642a0058d8b891a1b363698d9420295b585ab19183b30ad7324e991d44bba4846d0a0250dca8999a541da88dd440a9937192e695d12c15b846f0ade364cd139c4b3a4923626004e91216a4404a93206e44048d2 ++
      wordBlock 15 60 0x6f456b476a6201e405680d51302b63648cc981a42b4a97b45007a015c03589111b3a9235274ada3640ec88591ac90b9223481e91ad69840d888d91ad32006648ec91da43b5a81d90ada24044ec8d915322b4964ecca019d23489695ad6b5ec93dad815b03da216c480895b1a2636946f6 ++
      wordBlock 15 9 0x3666b627b235c443b8ca8c1738b1886751⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : AlphaIrreducible17Modes.m1656.check models[1]! input0=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input1 : Chunk := ⟨0,
      wordBlock 15 60 0x520d091494193a54a0c952e422c8d6215646a48d71883332a84790ad215d460c8d8e03ac0f381e9111626714852f2a5e58d8d1b63374299d1367274a5206b58d6b2c246850b2b2e5674ca999a9365494312f4274c9105282a54d9087220a4699d1554c71a38ad4a95a85e84c19222c883 ++
      wordBlock 15 4 0x215484720389483⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : AlphaIrreducible17Modes.m1787.check models[1]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix21112.fits)
  all_goals decide +kernel

def input2 : Chunk := ⟨1,
      wordBlock 15 60 0x81e91338a4294882b505a38b6717152f206a30d8e1b4c37409b393a4274c5206a4414ac2c605a2ab5816b2c2608509298e5444acb959d318a6554cd49b444a189819304260a4e889d32443488c94152a6254d9087220a469c990223c66411302a63569899ca17a4acc99584c189d02548 ++
      wordBlock 15 14 0xc42ca6298c04a10942a5034a0d211a46b11ae423c857518340f3⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : AlphaIrreducible17Modes.m1787.check models[1]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix21112.fits)
  all_goals decide +kernel

def input3 : Chunk := ⟨3,
      wordBlock 15 60 0x908c46a48d71911332a75890aca15a46c501d607940f4888b1330a4415ac2d1c5e40d461b1c36986e84dd127114e949d313c8a95958c109821794a8899a33350943130427444e99220a4464a9896a6442c88691a32568cc82b4c56b3121634715a92e225e44d8ca95a58c4b58a5664cac ++
      wordBlock 15 12 0x42b88c1148129115a28b586530caca274a94064214845⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : AlphaIrreducible17Modes.m1787.check models[1]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix21112.fits)
  all_goals decide +kernel

def input4 : Chunk := ⟨7,
      wordBlock 15 57 0x11a9235d133626715ac2f2a5e58dd126d152b2a5796152cd55a2ab59617942f594352b2e5674c2a99a93654919123525e84e8c9d3242b4a0a95312a6a54e4b532216468c8d391aa40d48d5981a320680ad01aa15e805700d6055c6ce2a0a56a4b1917914c64b58a17a481a⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : AlphaIrreducible17Modes.m1787.check models[1]! input4=true := by
  apply ModeRow.check_shared (columns := Suffix21112.fits)
  all_goals decide +kernel

def input5 : Chunk := ⟨8,
      wordBlock 15 54 0x11b1c0f3899c5214a44168e2f2c6868d461acc4d9c9d3140f28d05220b0a968aad605ac6b6b21794a1a95912b2e6554cd024604c149d193a6485095352a7481e910b221880f11ab30346440ed6215e5699007a2641632374698c940d42f49598952240d48d0⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : AlphaIrreducible17Modes.m1787.check models[1]! input5=true := by
  apply ModeRow.check_shared (columns := Suffix21112.fits)
  all_goals decide +kernel

def input6 : Chunk := ⟨9,
      wordBlock 15 58 0x94213a523526644ccac029291058c4bca979635186d30dd0a6314da29d31468291059aab4556b2c2f595912b3a6149304260a4e99215a4c84a9895352a725a990312216469c8d520567655015a15e46c0a8655a6402b81eb10a6242c6ce28525414bc89a19943333552a448d0⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : AlphaIrreducible17Modes.m1787.check models[1]! input6=true := by
  apply ModeRow.check_shared (columns := Suffix21112.fits)
  all_goals decide +kernel

def input7 : Chunk := ⟨10,
      wordBlock 15 60 0x405c85690aea230446500ba0794428899c5220b4717952f2c6868d461b4c37429b453c8a9595854b5956cac2f29435287a5644ace246048c89431304274c90a1264254c4a9a95392d4c81e9105234646ac95a203c6068ecaa01e56b3007a07a95a92c645c44d8ca6325034b58a66ac8d0 ++
      wordBlock 15 1 0x11ae⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : AlphaIrreducible17Modes.m1787.check models[1]! input7=true := by
  apply ModeRow.check_shared (columns := Suffix21112.fits)
  all_goals decide +kernel

def input8 : Chunk := ⟨11,
      wordBlock 15 58 0x2267168e2da25bc8bca9b1a4e94a06140ca9035854b58d6b2c2f285eb2b3a6689230250c4c0c98293a2274690a126425054a9b207a44348d191a7235480f103523566068c8d1d95405680d55b1c01e805700d6055c429890b1b38a149632343298c96b14a1999aa90a6441c8d0⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h8 : AlphaIrreducible17Modes.m1787.check models[1]! input8=true := by
  apply ModeRow.check_shared (columns := Suffix21112.fits)
  all_goals decide +kernel

def input9 : Chunk := ⟨12,
      wordBlock 15 59 0x5a316141029206646b8c419993405280cd1b1a366805303ce07a44ce291056acb18979636989b453a5274c5030a3414acac295856b58e5644acb99a3358891812f426084e8c9d324284a98953a40c488291a276b1015a15e5698ad66015c42989906864dd1ad6285e9286656648d0⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h9 : AlphaIrreducible17Modes.m1787.check models[1]! input9=true := by
  apply ModeRow.check_shared (columns := Suffix21112.fits)
  all_goals decide +kernel

def input10 : Chunk := ⟨13,
      wordBlock 15 60 0x250a4074c419993332a857600ec0f3899b1b54ad5979537449d314ac29595854b3556b02d635acb0bca17aca1a95112a2e565cb59985448c891a9304260a4d809d1242b4a0a9536469c8d592b440ac81a99033b4480ad01aa360569900ae01ac4858c6458c8d8c9ba34c64b58a66ac81a⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h10 : AlphaIrreducible17Modes.m1787.check models[1]! input10=true := by
  apply ModeRow.check_shared (columns := Suffix21112.fits)
  all_goals decide +kernel

def input11 : Chunk := ⟨21,
      wordBlock 15 59 0x12984c41c42b88591114ad616342c6a5e593a529595a2ab58d6b2c235848d287250f4a8b96c730ae6b11235260a4e8c9d3254d4a9d206640f488592b4407881a911e2356640cc8d1c2c3a2a76b1015a03542bc88d11232b59803d00ae01ac42928525414d0ca74e52b4b0b26162429⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h11 : AlphaIrreducible17Modes.m1787.check models[1]! input11=true := by
  apply ModeRow.check_shared (columns := Suffix21112.fits)
  all_goals decide +kernel

def input12 : Chunk := ⟨22,
      wordBlock 15 59 0x12116215c445895056b0bc817964ce8b5816b2ad955b5908d613043609439287a54413a3274c90ad282a54c9031207a442c990203c40d48d5981a32066440cc81c2c3b4476b100f202b40ea88d113a23605699007a015c035890a58c8dd1a6325034b0b25464c2c24684e812a4481a⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h12 : AlphaIrreducible17Modes.m1787.check models[1]! input12=true := by
  apply ModeRow.check_shared (columns := Suffix21112.fits)
  all_goals decide +kernel

def input13 : Chunk := ⟨23,
      wordBlock 15 60 0x82bd10a0ad616342c6a5e40bca9b635a2ab5816b2ad958461287250f4a6396b32d8e6159235260890a12a6a54e9033207a421c885932040ac81a99903a2a76b100f202b406a81d50af2234448c898113a2a1954c6ad3200f402b806b10a6242942934329d396164a19985848d09d02548 ++
      wordBlock 15 2 0xc0c9995⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h13 : AlphaIrreducible17Modes.m1787.check models[1]! input13=true := by
  apply ModeRow.check_shared (columns := Suffix21112.fits)
  all_goals decide +kernel

def input14 : Chunk := ⟨24,
      wordBlock 15 60 0x908c4074c0ca366805d1114b1a97902f2c6a30dd01ba24ceaa565614ac2a5acb08d650f4b59985248d498213a2485095312a6a54e90312066441495a203c40d488f181a32346640ed1203540ea85791232a19803d00d621494292c645c45319274e5034b58a50cca8c99584e81214c81a⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h14 : AlphaIrreducible17Modes.m1787.check models[1]! input14=true := by
  apply ModeRow.check_shared (columns := Suffix21112.fits)
  all_goals decide +kernel

def input15 : Chunk := ⟨25,
      wordBlock 15 58 0x819988346c65e40bcb1ba24e94b0a968aad605ac708c21194260943d298e545cb5996c730a66554d6224604c0c9d32441488694152a6c8199087220a4ad4990203c40ac88f190333207454ed1201e4056ad6600f402b88531214a149632343298c940d2d6294324e81214c81a⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h15 : AlphaIrreducible17Modes.m1787.check models[1]! input15=true := by
  apply ModeRow.check_shared (columns := Suffix21112.fits)
  all_goals decide +kernel

def input16 : Chunk := ⟨26,
      wordBlock 15 59 0x5a30942199346c700d221415ac2c685e58d46274a4e98a5656b0426086c1287250f4a6396c7358891813a64a99206240cc8439105256880f111e2356640cc8d1dac403c80ad11a23605432ad3200f402b885312a4a149a193746a5696162d62846928665464c2c24684c19214a548⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h16 : AlphaIrreducible17Modes.m1787.check models[1]! input16=true := by
  apply ModeRow.check_shared (columns := Suffix21112.fits)
  all_goals decide +kernel

def input17 : Chunk := ⟨27,
      wordBlock 15 60 0x332a85650ad402c806910a22164445295256a0ad616342c6a5e40bca9a8c374099d133aa74c508aa5656b02d655b2ab6b2118423584c128725b1cd62246a4c0c9b024284a0a953240c488292b5264081a99033a2a76b101aa23444e88d815a64035890a5414d8cac2c5ac530b09d02548 ++
      wordBlock 15 7 0x129826304c65908a42ac8d61883⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h17 : AlphaIrreducible17Modes.m1787.check models[1]! input17=true := by
  apply ModeRow.check_shared (columns := Suffix21112.fits)
  all_goals decide +kernel

def input18 : Chunk := ⟨49,
      wordBlock 15 60 0x68874c174433074635ce569cc8b995774343ce88d54ceab537453054e15dc5e98d8b1b1e74a6ce8d9d5b453795b4c36b2ed8d5b1cb63db2a76556cabda29b59593a3286688ad215a54b5a97b2b491a93a52f4a60d5b3ac21e485d107a40f4ad6b6374c7447aa22dd15c1578a1b3473791 ++
      wordBlock 15 4 0x76b4ee9aed4e6f4⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h18 : AlphaIrreducible17Modes.m1787.check models[1]! input18=true := by
  apply ModeRow.check_shared (columns := Suffix21112.fits)
  all_goals decide +kernel

def input19 : Chunk := ⟨50,
      wordBlock 15 60 0x6b50f641ed553a0b1a7a5635ae307360e8e119dd03ba2a1e7533aa835c63ba29768b057615dc5e99a2b3a4674c6ce8da31bc83796b4c1698ad65db1cb63db2ab6b06d6564e8ce81a42b4887b4549d297a5672ad9d610f2446505ca91a40f4886a8c7086e98e88f5d15c50d8c1b347368e ++
      wordBlock 15 5 0x60f4cde9b351a233548⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h19 : AlphaIrreducible17Modes.m1787.check models[1]! input19=true := by
  apply ModeRow.check_shared (columns := Suffix21112.fits)
  all_goals decide +kernel

def input20 : Chunk := ⟨52,
      wordBlock 15 60 0xa741a21b4acb1ae732aed31dd03ba2a1e54466a665501ab537452ed160a9c15d8c131b166d1cde59d2b3a636746f20de5ad305a61b6356c73654ecaada23b45193a3286688ad215ad4bc627b59491a93056d1ade5646b254e91ad2b5aa335acb07573218a1b34736726d1d6b32d8ced62⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h20 : AlphaIrreducible17Modes.m1787.check models[1]! input20=true := by
  apply ModeRow.check_shared (columns := Suffix21112.fits)
  all_goals decide +kernel

def input21 : Chunk := ⟨56,
      wordBlock 15 60 0xc91b92af281e902d227a57b545b15e7104e569ccaba8b7698ed65dd0d0aba2354476a66d5a9b9a3768aed6611ac23b8c171b1e366cc659b4737967156c64da29ba73796b5976c6add1ecaad9abb58da42b5a97b44f6b2c81d91ac90ba20f48d695ad6b2c2ad8d5dd15c157857b68aed62 ++
      wordBlock 15 12 0x65054c09bca3283650ad20dad65303a60b5c56c815913⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h21 : AlphaIrreducible17Modes.m1787.check models[1]! input21=true := by
  apply ModeRow.check_shared (columns := Suffix21112.fits)
  all_goals decide +kernel

def input22 : Chunk := ⟨57,
      wordBlock 15 60 0x6b58f6ae9795304b035923b4af6a8e6358e215cc9ba8e769943d288ed1aba99d7442e8a5dacc1598bd3182e363c6cd9bcb38ae748ce98da21b45368c6e9cde5ad8e5ba3d955b4436b06d63dacaca19a42b4887b594bd2b675910c90b9223282e9106356ee8ea64615ecd1cda3ad666cac ++
      wordBlock 15 7 0xe579dae62826f28ca15a563548⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h22 : AlphaIrreducible17Modes.m1787.check models[1]! input22=true := by
  apply ModeRow.check_shared (columns := Suffix21112.fits)
  all_goals decide +kernel

def input23 : Chunk := ⟨58,
      wordBlock 15 60 0xa60ba4634acb0ac62bcc6a5ccaba887698ed65dd0d0aba23b52a6a66d4ceab537346e8860acc6098c171b366d1ce2b9d233a636886d18dd39bcab796b4336a32d645acbb59d6c73654ecabd9abb4536b2b5a979595b3ab68d8d0c90b9223441e910710743d6a82dcd5c2bd8d833a73791 ++
      wordBlock 15 6 0x1daf5da96e98ce99aa45304⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h23 : AlphaIrreducible17Modes.m1787.check models[1]! input23=true := by
  apply ModeRow.check_shared (columns := Suffix21112.fits)
  all_goals decide +kernel

def input24 : Chunk := ⟨59,
      wordBlock 15 60 0xd233a5658af388272b4e655d473b4c76b2ee8688d54a9a99b533aa80dcacb9a37453054e0aec233856b1826362cda39bcb3a636886d14da31b88b74e6f2ade5ad465aceb639b357688ed65650cd221a54b5a979595b3ab88d8d0c911a46b4ad6a8ca1eb53230af6286cd1cda39bc8db19 ++
      wordBlock 15 8 0x6a9add29ba652f2a5eb4c12c816501⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h24 : AlphaIrreducible17Modes.m1787.check models[1]! input24=true := by
  apply ModeRow.check_shared (columns := Suffix21112.fits)
  all_goals decide +kernel

def input25 : Chunk := ⟨60,
      wordBlock 15 60 0x7b54e219cad3993732aea21dd150aba23550a6a675503b9a17346ed160f5c2b58577181e305c6c58d8f368e6f2ce2b9d29b1936886d14de56d0cdac8b59d6c6add1eca9d955b3576b2b2866910d2a5ecabda2b207921724464a9d107a469855b1ab774743d6a82dd15c1578a19b476d15 ++
      wordBlock 15 5 0x354d62bac6a9ba535ab⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h25 : AlphaIrreducible17Modes.m1787.check models[1]! input25=true := by
  apply ModeRow.check_shared (columns := Suffix21112.fits)
  all_goals decide +kernel

def input26 : Chunk := ⟨61,
      wordBlock 15 60 0x6746f6ae9826919d2b2c5798d6395a7326ed31dacd0aba23550a6a675501b9597342e88ddacc2338a0f1826362cd119b473a536886d14da31b88b74e6f2d6866d465ac8b5976b3ad8d5b1cd955b2af688ed146910d2a5ed652f4c953a20f48d695ad518e20ddd1d4c8c157857ad666cac ++
      wordBlock 15 4 0x6a98c56aed5b794⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h26 : AlphaIrreducible17Modes.m1787.check models[1]! input26=true := by
  apply ModeRow.check_shared (columns := Suffix21112.fits)
  all_goals decide +kernel

def input27 : Chunk := ⟨62,
      wordBlock 15 60 0xa609634dcad3993732aed31dacd0aba23b5336a81dd10ba237452ed1615dc6098c171b1e6f2ce919d31b1936886f2b6b2ed8d5b1cb747b2a76556d11dac1b595a42b4a97958f68ac886485c91192a7282e883d221a46b4ad6a8cd6b2c2ad8d5b883774743d6a82dcd5c1578d83388db19 ++
      wordBlock 15 6 0x18d5374a6e98d521ad5bdab⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h27 : AlphaIrreducible17Modes.m1787.check models[1]! input27=true := by
  apply ModeRow.check_shared (columns := Suffix21112.fits)
  all_goals decide +kernel

def input28 : Chunk := ⟨70,
      wordBlock 15 60 0x7b574c13246e959d2bcc579cad39937516ed6688d511da8535106a235503b8597196e8a5dacc5078a171826305c6c58d8db38b6756d14de5ad0cda61b6356c72d8f5ba3d955b2af68a3246688ad215ed65306b235a20f48d695ad6b3ad8d83ab88377475416e8ae0abc23d857b3a76d62 ++
      wordBlock 15 4 0xa74d76adad5b5ac⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h28 : AlphaIrreducible17Modes.m1787.check models[1]! input28=true := by
  apply ModeRow.check_shared (columns := Suffix21112.fits)
  all_goals decide +kernel

def input29 : Chunk := ⟨71,
      wordBlock 15 60 0xd6c0c6b18d73993732aea21da63ba07745446a88ed503ba29768aed660acc2bb8a133886748ce98d9d1b3ab68c6f20de5ad305b1ab6396c7add1ec2cdac1b5959303274688ad215a443daca4c149d2c81d910b2359217282e548d207aa3183ab1ab7320ee8e83ad505ba2b8d836566d15 ++
      wordBlock 15 6 0x33a6d304a741a2174ac6b5c⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h29 : AlphaIrreducible17Modes.m1787.check models[1]! input29=true := by
  apply ModeRow.check_shared (columns := Suffix21112.fits)
  all_goals decide +kernel

theorem span1656 : AlphaIrreducible17Modes.m1656.Ranked models[1]! AlphaPrefixes.p0 0 1 :=
  (ModeRow.Ranked.leaf (j:=0) (ids:=AlphaPrefixes.p0) input0 (by decide +kernel) h0)

theorem span1787 : AlphaIrreducible17Modes.m1787.Ranked models[1]! AlphaPrefixes.p32 0 29 :=
  (((((ModeRow.Ranked.leaf (j:=0) (ids:=AlphaPrefixes.p32) input1 (by decide +kernel) h1).append ((ModeRow.Ranked.leaf (j:=1) (ids:=AlphaPrefixes.p32) input2 (by decide +kernel) h2).append (ModeRow.Ranked.leaf (j:=2) (ids:=AlphaPrefixes.p32) input3 (by decide +kernel) h3))).append (((ModeRow.Ranked.leaf (j:=3) (ids:=AlphaPrefixes.p32) input4 (by decide +kernel) h4).append (ModeRow.Ranked.leaf (j:=4) (ids:=AlphaPrefixes.p32) input5 (by decide +kernel) h5)).append ((ModeRow.Ranked.leaf (j:=5) (ids:=AlphaPrefixes.p32) input6 (by decide +kernel) h6).append (ModeRow.Ranked.leaf (j:=6) (ids:=AlphaPrefixes.p32) input7 (by decide +kernel) h7)))).append (((ModeRow.Ranked.leaf (j:=7) (ids:=AlphaPrefixes.p32) input8 (by decide +kernel) h8).append ((ModeRow.Ranked.leaf (j:=8) (ids:=AlphaPrefixes.p32) input9 (by decide +kernel) h9).append (ModeRow.Ranked.leaf (j:=9) (ids:=AlphaPrefixes.p32) input10 (by decide +kernel) h10))).append (((ModeRow.Ranked.leaf (j:=10) (ids:=AlphaPrefixes.p32) input11 (by decide +kernel) h11).append (ModeRow.Ranked.leaf (j:=11) (ids:=AlphaPrefixes.p32) input12 (by decide +kernel) h12)).append ((ModeRow.Ranked.leaf (j:=12) (ids:=AlphaPrefixes.p32) input13 (by decide +kernel) h13).append (ModeRow.Ranked.leaf (j:=13) (ids:=AlphaPrefixes.p32) input14 (by decide +kernel) h14))))).append ((((ModeRow.Ranked.leaf (j:=14) (ids:=AlphaPrefixes.p32) input15 (by decide +kernel) h15).append ((ModeRow.Ranked.leaf (j:=15) (ids:=AlphaPrefixes.p32) input16 (by decide +kernel) h16).append (ModeRow.Ranked.leaf (j:=16) (ids:=AlphaPrefixes.p32) input17 (by decide +kernel) h17))).append (((ModeRow.Ranked.leaf (j:=17) (ids:=AlphaPrefixes.p32) input18 (by decide +kernel) h18).append (ModeRow.Ranked.leaf (j:=18) (ids:=AlphaPrefixes.p32) input19 (by decide +kernel) h19)).append ((ModeRow.Ranked.leaf (j:=19) (ids:=AlphaPrefixes.p32) input20 (by decide +kernel) h20).append (ModeRow.Ranked.leaf (j:=20) (ids:=AlphaPrefixes.p32) input21 (by decide +kernel) h21)))).append ((((ModeRow.Ranked.leaf (j:=21) (ids:=AlphaPrefixes.p32) input22 (by decide +kernel) h22).append (ModeRow.Ranked.leaf (j:=22) (ids:=AlphaPrefixes.p32) input23 (by decide +kernel) h23)).append ((ModeRow.Ranked.leaf (j:=23) (ids:=AlphaPrefixes.p32) input24 (by decide +kernel) h24).append (ModeRow.Ranked.leaf (j:=24) (ids:=AlphaPrefixes.p32) input25 (by decide +kernel) h25))).append (((ModeRow.Ranked.leaf (j:=25) (ids:=AlphaPrefixes.p32) input26 (by decide +kernel) h26).append (ModeRow.Ranked.leaf (j:=26) (ids:=AlphaPrefixes.p32) input27 (by decide +kernel) h27)).append ((ModeRow.Ranked.leaf (j:=27) (ids:=AlphaPrefixes.p32) input28 (by decide +kernel) h28).append (ModeRow.Ranked.leaf (j:=28) (ids:=AlphaPrefixes.p32) input29 (by decide +kernel) h29))))))


end Seven.GateBits.AlphaIrreducible17Rows0
