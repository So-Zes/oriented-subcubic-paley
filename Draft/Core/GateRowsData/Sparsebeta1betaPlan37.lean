module

public import Draft.Core.GatePointBits
public import Draft.Core.GateChunkBits

@[expose] public section

/-! # Single-request tests for the signed exterior colours -/

namespace Seven.GateBits.Sparsebeta1betaPlan37

open GateTable PointBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def codes532 : Array Nat := (wordBlock 8 60 0xe1000000e100e100e1000000e100e100e1000000e100e100e1000000e100e100e1000000e100e100e1000000e100e100e1000000e100e100e1000000 ++
      wordBlock 8 4 0xe100e100).toArray
def d532 : Chart :=
  let commands : Array Action := #[.empty, .directed .zero (.low 5)]
  ⟨[.tip,.tip,.mark,.run,.mark,.run],[2,14,14,49,14,49],(wordBlock 1 60 0x8a8a8a8a8a8a8a8 ++
      wordBlock 1 4 0xa).toArray.map (fun i => commands[i]!)⟩

def b532_0 : List Nat := wordBlock 24 48 0xc83ea0c7c0dfc5b49cc29fd3c27ee7c27c9bc27a4fc279d1c02ccabf440abec14fbc3036bbebb0bbe9c6bbe52ebbe184ba9294b9f4dab81e94b31cebb15cd6b05760aecc50aeb98eaeb3d0aeb153aeb0b2ac39afab16eeaac65ca46171a3993ea2ff289cd0ce9be4ca9b246f963baa8df8d088525b8541c880f8d37883a676f2a77226326f896c6a9fb16968aa690618
theorem h532_0 : d532.checked b532_0=true := by decide +kernel

def bad532 : List Nat := b532_0
theorem ok532 : d532.checked bad532=true :=
  h532_0

def codes534 : Array Nat := (wordBlock 8 60 0xe100e187000fe100e100e187ed87e100e100e100ed87e100e100e100000fe100e100e187000fe100e100e187ed87e100e100e100ed87e100e100e100 ++
      wordBlock 8 4 0xfe100).toArray
def d534 : Chart :=
  let commands : Array Action := #[.empty, .directed .zero (.low 5), .directed (.high 3) (.low 3), .directed (.high 5) (.low 5), .directed (.low 5) .zero]
  ⟨[.tip,.tip,.mark,.run,.mark,.run],[2,14,14,49,14,49],(wordBlock 3 60 0x20a10820a68820868820810820a10820a688208688208 ++
      wordBlock 3 4 0x108).toArray.map (fun i => commands[i]!)⟩

def b534_0 : List Nat := wordBlock 24 60 0x76ce1576c97d76bb537695cf769137746a2b746936745674744f5f744c9c744bbc7413d873e4c273e2d872a70672726e7196a46fcb446fc2da6fb0186fa3146f9d566f7d906f77d26e03256e00d96cba1e6cb5326cb4c26cadde6c82fe6c81d86c57296b7bd16b73346b4db06b4b966b39676b30656b2d866ae55d6adfd26abb746a14be6a0f006a01fc69f6df69accc551c8454c08854bf62459019458f864585d13dfcdf3db6fb3db6062e495726a20f1767c2 ++
      wordBlock 24 40 0x8b3b4f86cfe6866b4186486485551e85210d851cd8850a1685039484f75484f0d283b53083b49d839e9a83925a838f19838ca3838c6b82aa5e82a7e181250c811ab48107f280f53080e98380cfac80c92d80c3ff7ef0337eede77e8fee7e69427c128a7be4fc7bda44798547791ac77775f576e19e76e0d7
theorem h534_0 : d534.checked b534_0=true := by decide +kernel

def b534_1 : List Nat := wordBlock 24 60 0xaeb98eaeb3d0aeaed6adbff6ac6274aa037fa274c5995011992f24992966991c6299182a9917c899179799173598365198343598340498334098330f980e7e97fe0b97fb2c97cc4797cb8397cb2197ca5d97c34597b8c0976cc197657b964478961ef4961bb3960f7095e6ae95d3ec95d0ab95c83e95bede95bcf494b253947aff932f7e932cd0931a0e8e909a8e7d448e0f988df7aa8dbf648daca28da6208d99e08d969d8d935e8cec768ce9f98b662f8b60d3 ++
      wordBlock 24 32 0xc8d545c8cca8c8af7ec8a724c892a7c42e55c3aaa5c3a9b7c27ee7c27a4fc277a1c1e534c15b95c158b6c1108dc10e55c0e643be4483be42a7bbebb0bbe52ebbdfd2bbb36abab9a1b9a448b1e366b1dda8b1d0a4b1caddb17ab2af49afaf48a5
theorem h534_1 : d534.checked b534_1=true := by decide +kernel

def bad534 : List Nat := (b534_0 ++ b534_1)
theorem ok534 : d534.checked bad534=true :=
  (PointBits.Chart.checked_append _ h534_0 h534_1)

def codes544 : Array Nat := (wordBlock 8 60 0xe100e100e100e100e100e100e100e100e100e100e100e100e100e100e100e100e100e100e100e100e100e100e100e100e100e100e100e100e100e100 ++
      wordBlock 8 4 0xe100e100).toArray
def d544 : Chart :=
  let commands : Array Action := #[.empty, .directed .zero (.low 5)]
  ⟨[.tip,.tip,.mark,.mark,.run,.run],[2,14,14,14,49,49],(wordBlock 1 60 0xaaaaaaaaaaaaaaa ++
      wordBlock 1 4 0xa).toArray.map (fun i => commands[i]!)⟩

def b544_0 : List Nat := wordBlock 24 60 0x87843786c18d85a3c88521b584ff2d84fdd68394608393c68313428292108275ed8270b881eec87b39137a0e51799dc57982cb78d31576c1377693b4768e5875bf41750b8574343f74335f73ae63737f7e737ce772deb6713c1d7103d77099cb6f95a56f59f66f57486f0fe16e0c266dd3e06dd2ad6ccefe6c842b6c83286bb1c96b413d6b28f16acb276aaa386a91586a0dd969d593699e74698abc69204e691b266800d2679664670dee668aa0660c7a65704c ++
      wordBlock 24 30 0xc88265c8249bc7674dc72f07c6749ac25ef0c1dcf9c16c6dc03909c000c3bfb5ecbb29cbb38071b30fe5b2f799b299cfb278e0acb6199921be99218b98e978981cdc981c179800b99795b79795589766d291e8e68923d687e201
theorem h544_0 : d544.checked b544_0=true := by decide +kernel

def bad544 : List Nat := b544_0
theorem ok544 : d544.checked bad544=true :=
  h544_0

def codes550 : Array Nat := (wordBlock 8 60 0xe100e100e100e100e100e10000000000e100e100e100e100e100e10000000000e100e100e100e100e100e10000000000e100e100e100e100 ++
      wordBlock 8 4 0xe100e100).toArray
def d550 : Chart :=
  let commands : Array Action := #[.empty, .directed .zero (.low 5)]
  ⟨[.tip,.tip,.mark,.mark,.run,.run],[2,14,14,14,49,49],(wordBlock 1 60 0xaaa0aaa0aaa0aa ++
      wordBlock 1 4 0xa).toArray.map (fun i => commands[i]!)⟩

def b550_0 : List Nat := wordBlock 24 60 0xc75b3ec73ee8c5b4fec42b14c2a4fec2a4cdc2a12ac29e4bc2795ac1ce3cc19597be81c3bbf13dbbef84bbef22bbeb7fbbe1edbb6defba5d90b9d91bb78264b5a3acb59fa7b2d0beb2a114b0108eae86a4ae85e0ae8489ae83c5ae72bcad8008abeed9aa6023a93434a65b25a65877a4325da32973a211d09e98bc9e97659cd68c9bde489b66da94d86a90cc559058578f44b68a8b688998b485dc0e856221804c8f7c5c6c7aaab278ef3878916e70c8b0705824
theorem h550_0 : d550.checked b550_0=true := by decide +kernel

def bad550 : List Nat := b550_0
theorem ok550 : d550.checked bad550=true :=
  h550_0

def codes552 : Array Nat := (wordBlock 8 60 0xe100e1a9e1a9e100e100e1a9e18be1a9e100e1a9e1a9e100e100e1a9e18be1a9e100e1a9e1a9e100e100e1a9e18be1a9e100e1a9e1a9e100e100e1a9 ++
      wordBlock 8 4 0xe18be1a9).toArray
def d552 : Chart :=
  let commands : Array Action := #[.directed (.high 4) (.low 4), .directed .zero (.low 5), .empty, .directed (.low 4) (.high 4)]
  ⟨[.tip,.tip,.mark,.mark,.run,.run],[2,14,14,14,49,49],(wordBlock 2 60 0x644664746446647464466474644664 ++
      wordBlock 2 4 0x74).toArray.map (fun i => commands[i]!)⟩

def b552_0 : List Nat := wordBlock 23 60 0xd5d821ab9adf57204eadd56d5a807ab4fd75654a6ac1f4d58267aaf7bf55be96a2a2dd44199a8630f50bb5ea0e0ad40953a7ed234f8f3e9f186d3d145a7a21b4f03ee9df25d3b3bda757134e631e9c707d38917a70cd34e18169b9a1d360819346772683d64ce2dc963b39288a324d26552480aa3a9152fe4e2d12b45a0968ae5a0f81335f008abdc7d3637a2cbaa3817546fa97b2c4dd3c49ba780f72bc1c96842eea8e5dd50c7ca1d87efba ++
      wordBlock 23 40 0xd8a895b144eb627f1ec4e8cd8986bb12eb762130ebb0d4d74ee7ae784b5ca58eb8b50d7093fae07bf5bc91eb788ed6de5badb75b5b2e9eb65ccd6befbad733f5ae35eb55bad6a615ad47775a4d4eb4048d66dcfacc6ff5942f6b1efdd62b39ac30ef58419eb02dad5f2f3abe5175780c6aed8d
theorem h552_0 : d552.checked b552_0=true := by decide +kernel

def b552_1 : List Nat := wordBlock 24 60 0x80edce7ec11f7ea6857e48bb7c030c791a77772b4f76fccb76eb6176ea0976cf3e76c14276b31b769f017699a57696f87695a1768c3f7502557462b474517a7450237434c174336a7430bc742cb774196574180e74177b7416b774140974107a7404ea73fd7073fc1973f252728dc17175566fb8b36fb35a6fa9f96fa5f16f96416f89ce6f84756f81c76f7b146f5eee6f5ae96cea8e6cbc396cb2456cae406c83c46c826d6c7fbf6c7bba6c67706c636b6c553f ++
      wordBlock 24 40 0x9558a594a0239467dd9331fa8e92818e21f58dcde28cb7728b7488867d9b85ecb5854caf85333c8529db85272b8522038514698513128504578501a984faf684eee583ced683cc2883b0fa8398198396c283941483900f8378b48368708365c2835eac835d55835c2f835bfe83595083578e83535381db11
theorem h552_1 : d552.checked b552_1=true := by decide +kernel

def b552_2 : List Nat := wordBlock 24 49 0xc8d297c8cf00c8cdf6c8b8f1c8b643c71dffc5c171c2d0d3c2ad9dc2988dc18aadc12475c11d4ec11c60c0ed24c0e91fbe8feabc0d91bbff64bbdeacb943feb28c97b1c02eb1b9b2b1b92db19333b191dcb0379baebf4caeadb1aea329a9d409a240e799584b98e9a998e97898e85298e8219833729800b998002697fb5d97faca97c12a9766d29765dd97642497632f95e3f9
theorem h552_2 : d552.checked b552_2=true := by decide +kernel

def bad552 : List Nat := (b552_0 ++ (b552_1 ++ b552_2))
theorem ok552 : d552.checked bad552=true :=
  (PointBits.Chart.checked_append _ h552_0 (PointBits.Chart.checked_append _ h552_1 h552_2))

def codes578 : Array Nat := (wordBlock 8 60 0xa10ba10ba10ba10b00000000000000000000a1000000a1000000000000000000a10ba10ba10ba10b00000000000000000000a1000000a100 ++
      wordBlock 8 4 0x0).toArray
def d578 : Chart :=
  let commands : Array Action := #[.empty, .directed .zero (.low 4), .directed (.low 4) .zero]
  ⟨[.tip,.tip,.run,.mark,.mark,.run],[2,14,49,14,14,49],(wordBlock 2 60 0x6666000004040000666600000404 ++
      wordBlock 2 4 0x0).toArray.map (fun i => commands[i]!)⟩

def b578_0 : List Nat := wordBlock 24 60 0x5a51f053fa4d53fa464fdfdd4fdfd648d9cb48d9c4431fd5431fc041129d4112883b36963b36733a2ffa3a2fd7311ca2311c862e05c528bf8a27bda927bda223790e2378eb22727222724f1f60d11f60c31dc4331dc42c1d5e171d5e101c2f831c2f751703aa14d11114d10a12835d12834811bd3d11bd360fba750fba6e0eb9dc0eb9c00c76810c766c0b75cc0b75b00a69490a693409431e0942fb075d9d075d8f062ee4062ec8052df5052dee031836031828 ++
      wordBlock 24 40 0x8f5c6b8f5c418d47ba8d47a58b41fb8b41d18a43be8a43b084fcd284fcc483e7b87fb6d37fb6b07eb0377eb0147c9fb97c9fa47b8c287b8c21785ada785ad37441c87213387213236ffbe26ab7386ab73169b58e69b580691f85691f5b67a0e467a0cf6758476758326674bd66749a5f6e4e5f6e2b5a5205
theorem h578_0 : d578.checked b578_0=true := by decide +kernel

def b578_1 : List Nat := wordBlock 24 26 0xc678f9c678cfbc9fedbc9fcaaf26efaf26da9d9c039d9be09c21f19c21dc9a34939a346997745b9774389720bf9720959700e59700d094a37094a36993a20993a1f4928db2928da49194d19194bc
theorem h578_1 : d578.checked b578_1=true := by decide +kernel

def bad578 : List Nat := (b578_0 ++ b578_1)
theorem ok578 : d578.checked bad578=true :=
  (PointBits.Chart.checked_append _ h578_0 h578_1)

end Seven.GateBits.Sparsebeta1betaPlan37
