module

public import Draft.Core.GatePointBits
public import Draft.Core.GateChunkBits

@[expose] public section

/-! # Single-request tests for the signed exterior colours -/

namespace Seven.GateBits.Sparsebeta1betaPlan284

open GateTable PointBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def codes4632 : Array Nat := (wordBlock 8 60 0xe3e30000e3e300000000000000000000a1000000a10000000000000000000000e3e30000e3e300000000000000000000a1000000a1000000 ++
      wordBlock 8 4 0x0).toArray
def d4632 : Chart :=
  let commands : Array Action := #[.empty, .directed .zero (.low 4), .directed (.low 1) (.low 5)]
  ⟨[.tip,.tip,.run,.mark,.mark,.run],[2,14,49,14,14,49],(wordBlock 2 60 0xa0a0000040400000a0a000004040 ++
      wordBlock 2 4 0x0).toArray.map (fun i => commands[i]!)⟩

def b4632_0 : List Nat := wordBlock 24 15 0xc5d73cc196ddba9123b96dd1b8fd45b1e939ac37ceab7c3aa8b868a3dc6ea1a88ca1830850a8a545181e3baeac
theorem h4632_0 : d4632.checked b4632_0=true := by decide +kernel

def bad4632 : List Nat := b4632_0
theorem ok4632 : d4632.checked bad4632=true :=
  h4632_0

def codes4636 : Array Nat := (wordBlock 8 60 0xe3e30000e3008700e3e30000a100a100a1e30000a100a100a1e30000e3008700e3e30000e3008700e3e30000a100a100a1e30000a100a100a1e30000 ++
      wordBlock 8 4 0xe3008700).toArray
def d4636 : Chart :=
  let commands : Array Action := #[.empty, .directed (.low 1) (.low 5), .directed .zero (.low 4), .directed (.high 3) (.low 3)]
  ⟨[.tip,.tip,.mark,.run,.mark,.run],[2,14,14,49,14,49],(wordBlock 2 60 0x504c50889088904c504c5088908890 ++
      wordBlock 2 4 0x4c).toArray.map (fun i => commands[i]!)⟩

def b4636_0 : List Nat := wordBlock 24 60 0xaeb754aea492ae91d0ae7f0eae6c4cae4dabaddbf9adc937adb675adb3c7ada3b3ad90f1ad8e43ad8b95ad838bad7e2fad78d3ad6b6dac27bfaaf128aaf087a6adaea69aeca6882aa67568a672baa662a6a64fe4a6452ca63fd0a63d22a63a74a6326aa34ff6a2ec5aa2eb5e9efef79eec359ee17d9ed9739ed4179ec6b19eb3ef9ea12d9e8e6b9e890f9e86619e83b3965cc1965c438ebe538ebd577f80207f7f4e32c63a32b12a3299d03285ba326f853259b4 ++
      wordBlock 24 40 0xbc0049bbed87bbdac5bbc803bbb823bba561bb929fbb8ff1bb7fddbb6d1bbb6263bb5a59bb57abbb4fa1bb4a45bb4797b9d0fab7d42eb7d31db60b23b605c7b5f861b5e59fb5d2ddb5c01bb5bd6db5ad59b59ff3b59a97b597e9b5953bb2c9b9b2a4acb266f5b0dd0bb00cdeb00cd7af5321aedcd8aeca16
theorem h4636_0 : d4636.checked b4636_0=true := by decide +kernel

def b4636_1 : List Nat := wordBlock 24 38 0xc74df8c7164cc6bff9c63cabc5a2b5c5a2a7c53704c467b9c454f7c44a3fc44235c43cd9c43a2bc42f73c424bbc41cb1c409efc40493c3f72dc3ac25c2e66ec2d3acc2c0eac2ae28c29b66c288a4c275e2c1847ec171dfc0d92fbfd293be9c23be9c07be48a9bdc5eebc388fbc25cdbc130b
theorem h4636_1 : d4636.checked b4636_1=true := by decide +kernel

def bad4636 : List Nat := (b4636_0 ++ b4636_1)
theorem ok4636 : d4636.checked bad4636=true :=
  (PointBits.Chart.checked_append _ h4636_0 h4636_1)

def codes4638 : Array Nat := (wordBlock 8 60 0xe3000000e3000000e3000000a1a10000a1e3a100a1a10000a1e3a100e3000000e3000000e3000000e3000000a1a10000a1e3a100a1a10000a1e3a100 ++
      wordBlock 8 4 0xe3000000).toArray
def d4638 : Chart :=
  let commands : Array Action := #[.empty, .directed .zero (.low 4), .directed (.low 1) (.low 5)]
  ⟨[.tip,.tip,.mark,.run,.mark,.run],[2,14,14,49,14,49],(wordBlock 2 60 0x808080506450648080808050645064 ++
      wordBlock 2 4 0x80).toArray.map (fun i => commands[i]!)⟩

def b4638_0 : List Nat := wordBlock 24 60 0xbb5a5dbb5a59bb5a33ba6cc5ba23d8b91007b7484ab4b7c4b35511b2b1feb28c7aad9100ad90f1ad90ddac102fabc742aab371a8d6d7a5c303a4e1e4a498f7a38526a1e87aa05e909ab4b69a8d0d9a820a9929de9929c997fb7d97fb5a976db1976d87827b72827b6b827b5d827b488270af738bba738bb3738ba5738b9073865c6e17066e16ff6e16f16e16dc6e144262c5b75ce90e55bac351ee394e1bef460c8b44304f3fbf593b3a1939019738910e37aff5 ++
      wordBlock 24 9 0xc82cfcc7560bc70b03c44235c44222c4420dc181fec16f3cc007fa
theorem h4638_0 : d4638.checked b4638_0=true := by decide +kernel

def bad4638 : List Nat := b4638_0
theorem ok4638 : d4638.checked bad4638=true :=
  h4638_0

def codes4646 : Array Nat := (wordBlock 8 60 0xa1000000a1000000000000000000000000000000000000000000000000000000a1000000a1000000 ++
      wordBlock 8 4 0x0).toArray
def d4646 : Chart :=
  let commands : Array Action := #[.empty, .directed .zero (.low 4)]
  ⟨[.tip,.tip,.run,.mark,.mark,.run],[2,14,49,14,14,49],(wordBlock 1 60 0x8800000088 ++
      wordBlock 1 4 0x0).toArray.map (fun i => commands[i]!)⟩

def b4646_0 : List Nat := wordBlock 24 6 0xc5290ec12e5bb93f1fb21ed1aba688a139bd
theorem h4646_0 : d4646.checked b4646_0=true := by decide +kernel

def bad4646 : List Nat := b4646_0
theorem ok4646 : d4646.checked bad4646=true :=
  h4646_0

def codes4648 : Array Nat := (wordBlock 8 60 0xe3e300000000000000a10000e3000000e300000000000000e3000b00e3e30000e3e3000000e30000a1e30000a1000000a1000000a100a10000000000 ++
      wordBlock 8 60 0xa10000e3000000e300000000000000e3000b00e3e30000e3e3000000e30000a1e30000a1000000a1000000a100a10000000000e3e30000 ++
      wordBlock 8 8 0xe3e30000e3e30000).toArray
def d4648 : Chart :=
  let commands : Array Action := #[.empty, .directed .zero (.low 5), .directed (.low 1) (.low 6), .directed (.low 5) .zero]
  ⟨[.tip,.tip,.mark,.mark,.mark,.mark,.run],[2,14,14,14,14,14,49],(wordBlock 2 60 0xa000108080008ca0a0206040404400 ++
      wordBlock 2 60 0x108080008ca0a0206040404400a0 ++
      wordBlock 2 8 0xa0a0).toArray.map (fun i => commands[i]!)⟩

def b4648_0 : List Nat := wordBlock 25 60 0x966b58cad5f965503012a311c94c82a49c88464c7c99259d8492baa948bf9da426be120f13e90780c4738836395a7b18eb058961aec4404b6216cad0f31cd872de543721a61af00b0cd7cf866b9ec326ed61897d30aabf785347d428f87a0fcf9106740d812a204078d4200d4d6f628537a204fbcff4fde5472af27b637915f83c8abfde3cb6ef1a2b378bbebbc002addbe5c0ec336475f31dbaef6b5d31890e56d69717928b7c0b11aeb892d52ca0695677b432fc19ceb34ccd331 ++
      wordBlock 25 40 0xbd66125dcec7eed636976b0bfba60ad5ba66cacdf3796587f1b2afdfd943d6ec8b86763f3aeb1d1a558c0a0ac494c560943fad1b99d68560ab429df583756a93c4ad4718c297d00d4a70dea52052d28a212931f9147cdf8a3726cd16452e883c4b42f763a12b4dd08be36845cd341a5ee9fff2e4fe62da773a2d398fde
theorem h4648_0 : d4648.checked b4648_0=true := by decide +kernel

def b4648_1 : List Nat := wordBlock 26 60 0x9e96302774d209d6158a7333439cccac27310399c408326f5ee09bbd7266ef4d49b546a26d50829b42e6e6936129a3388666e3f399affd2652130994732264b2bc991a11e63c77f98ea822639f4d98e2b4a630f9098b23c2610132982f74260bc4b98008f25ffce297f823a5fd4b097e11325eae8097a30265e836e97860fe5df00d976895a5d9fa9976207a0d5fa07410cf5b131ba6b405fdab16f569d07698f505462cd7918301f660904218218d660721c981154a5f489e97c69915ef23257ba097 ++
      wordBlock 26 40 0xa5fda4697f660a5fd67297f56ba5c5212947161a508ebe940637a4883ea8febc7a39d01a8e29f9a30730689c41fa1f802287de1ea1eddea87b6e7a0f9f86839c77a076db681daa9a07691e81d983a018c7e7f82079f64b6a7d74cf9f484a27bd2c19ee2d827b7f829edd5767b70949eda0aa7b67979ed34ae7afcc79eb455a7aa924
theorem h4648_1 : d4648.checked b4648_1=true := by decide +kernel

def b4648_2 : List Nat := wordBlock 26 60 0xb0e06dec187d0b039c22c0bed6aed9aaabb648faed31d6bab445aeacf8ebab3b2aeacd42b9d54dae5e8b2b93f9fae4a722b8f435ae22402b77004addbf4eb76f0faddbb7ab55fbcad43d62b4d9c5ad20f42b46e90ad10e12b41b52acf2bbab12a78ac25402af4542abbde42aeda11ab1ea42ab2d1daa33fa2a6c2b0a9419aaa50544a92da7aa4b578a8aa1029edca8a7a37429dfa9ba7202629c10d0a6ae66e9ab5f8a6ad1c29aa987a69d21a9a7360a6990329a55e1a670d12996f10a651b7a98f67a ++
      wordBlock 26 40 0xb8764c2dff304b7937a6de4cf4b76fed6ddbec0b6f6252dbb188b669142d84ffbb608e56d81da6b6064fed8162fb5e6036d79718b5de1ded75045b5d328ed6abdbb5a0ea6d3a416b4e8ed2d3a22cb4e872ad2e698b47e43ad16f70b44f39ecdfe5cb36b7e2cd7865b3434c2cbfe59b29465ec9e3ecb264e22c95df5b23cb02c7b5fa
theorem h4648_2 : d4648.checked b4648_2=true := by decide +kernel

def b4648_3 : List Nat := wordBlock 26 60 0xc32fa6f0ca6ddc314db30c2b3ac2f6b5b0b2282c2c73d70ad9f8c2ac0ef0aaf77c2abc570aae51c27e38307080bc16b903057087c0b4f0f00cfbcc029e2b009f7fc015c9afec284bfa694afe9247bf927bafb21cdbeb45a6fa30a1bda3692f68473bd995caf65d67bd8543af4806cbd160eaf4502fbd09782f407d6bd016eaf364f2bccf302f0ec57bc384f6f05b43bc019e6f00648bc01612f00553bbe7ebeee6504bb99102ee63debb98c6aea9ca6ba130fee827e4b97ce82e49f4bb91bc46e3e668 ++
      wordBlock 26 27 0x323c122c87d01f21dbecc854cff212b0dc7784ff1ca7aec6d11f319bf27c669c33191e5fc63d8b7176220c5ce7bb16e98ac5692df158c9cc5473531503efc536ef7119067c464017118fd4c463dcb0d6fd7c355ef30ccf0f
theorem h4648_3 : d4648.checked b4648_3=true := by decide +kernel

def bad4648 : List Nat := ((b4648_0 ++ b4648_1) ++ (b4648_2 ++ b4648_3))
theorem ok4648 : d4648.checked bad4648=true :=
  (PointBits.Chart.checked_append _ (PointBits.Chart.checked_append _ h4648_0 h4648_1) (PointBits.Chart.checked_append _ h4648_2 h4648_3))

def codes4650 : Array Nat := (wordBlock 8 60 0xe3e30000e3000000e3000000a1e30000a1e30000a100a100a100a100e3e30000e3e30000e3000000e3000000a1e30000a1e30000a100a100a100a100 ++
      wordBlock 8 4 0xe3e30000).toArray
def d4650 : Chart :=
  let commands : Array Action := #[.empty, .directed .zero (.low 4), .directed (.low 1) (.low 5)]
  ⟨[.tip,.tip,.run,.mark,.mark,.run],[2,14,49,14,14,49],(wordBlock 2 60 0xa0808060604444a0a0808060604444 ++
      wordBlock 2 4 0xa0).toArray.map (fun i => commands[i]!)⟩

def b4650_0 : List Nat := wordBlock 24 60 0xbe9c4ebe8b14be50b3bd81cabb7059bb6f36ba182bb95861b957ceb6e1e3b4fac5b37da5b30e3fb2ffe4b1fe12b1f790b0ed50add268acc91eacc828abbc8aabbb95aafb38a9850aa8854da48d4aa3cceda15828a15702a0bf0e9b99009b02f09945bb98fab3981c1597f6916ae6346ae62d6a02536a0245683a60683a4462d8a7628d9f5f605959e85f59524f590b4b51dd00516cd64e2f704e09ec4c73f842a72d41ebca3e3c533e176236e9173523d4344a97 ++
      wordBlock 24 12 0xc7fa74c7f1d7c7d3fbc5ef8ac5dfd8c4d68ec3ccafc2c3fac2c365c1b4b7c1a815bf9581
theorem h4650_0 : d4650.checked b4650_0=true := by decide +kernel

def bad4650 : List Nat := b4650_0
theorem ok4650 : d4650.checked bad4650=true :=
  h4650_0

def codes4654 : Array Nat := (wordBlock 8 60 0xe3a100000000000000000000e300000000000000a1000000a1e3a10b00000000a1e3000000000000a10000000000a100a1000000 ++
      wordBlock 8 60 0xe3a100000000000000000000e300000000000000a1000000a1e3a10b00000000a1e3000000000000a10000000000a100a100000000000000 ++
      wordBlock 8 8 0x0).toArray
def d4654 : Chart :=
  let commands : Array Action := #[.empty, .directed .zero (.low 5), .directed (.low 1) (.low 6), .directed (.low 5) .zero]
  ⟨[.tip,.tip,.mark,.mark,.mark,.mark,.run],[2,14,14,14,14,14,49],(wordBlock 2 60 0x90000080004067006000400440 ++
      wordBlock 2 60 0x9000008000406700600040044000 ++
      wordBlock 2 8 0x0).toArray.map (fun i => commands[i]!)⟩

def b4654_0 : List Nat := wordBlock 26 60 0x9cd60d26f8ae49b66e2a656e50995233265234899361026467b498fdca263ac2098e1a72614c3a9836eba60b62a982429a60201a97fea5a5fd51297d921a5f1f0c97be6225ed40497a23f25e3df497861c25da7e497573724cd0638b786aa13663083bccd1f00469767c331d1167d6f500a9b227765d85e7d58f5714f637f93d1d724f2b3993c3c5a47e9935045f6340e8f3d03334340ba0ece7d0cb39bbecce6341f3983a6cc9c115325ec20c957fe32492d0c924813249088bab10f26f084c5de53a ++
      wordBlock 26 40 0xc40b6270c5120c269bcf05f9f8bcd264eeefa7ebb85966edc099b60df7ed7e220b5dc652d756c7b5c0422d6cb6fb5a6cced6907cb59d6becae8cfae68bcab6d405ad8ed1eb3d329a6a63929a4072a67754299cfe6a6628ea996cc4a657d6a9921bca63bb3a7bfda79ef20367b1c8f9ec31e67ae9a39ea6fb67a60fb9e943967a3b77
theorem h4654_0 : d4654.checked b4654_0=true := by decide +kernel

def b4654_1 : List Nat := wordBlock 26 2 0xc7338cb115f05
theorem h4654_1 : d4654.checked b4654_1=true := by decide +kernel

def bad4654 : List Nat := (b4654_0 ++ b4654_1)
theorem ok4654 : d4654.checked bad4654=true :=
  (PointBits.Chart.checked_append _ h4654_0 h4654_1)

def codes4656 : Array Nat := (wordBlock 8 60 0xe3a10000000000000000000000000000e300000000000000e3e30000a1e3a100a1e300000000000000000000a100a100a100000000000000 ++
      wordBlock 8 60 0xe3a10000000000000000000000000000e300000000000000e3e30000a1e3a100a1e300000000000000000000a100a100a100000000000000e3e30000 ++
      wordBlock 8 8 0xe3e3000000000000).toArray
def d4656 : Chart :=
  let commands : Array Action := #[.empty, .directed .zero (.low 5), .directed (.low 1) (.low 6)]
  ⟨[.tip,.tip,.mark,.mark,.mark,.mark,.run],[2,14,14,14,14,14,49],(wordBlock 2 60 0x900000008000a064600000444000 ++
      wordBlock 2 60 0x900000008000a064600000444000a0 ++
      wordBlock 2 8 0xa000).toArray.map (fun i => commands[i]!)⟩

def b4656_0 : List Nat := wordBlock 26 60 0x82ab79a0aa08082a81c9cf772473d9c41cf67096e44b01b8f7f46e3df618e420d63214f18900db624012188ff22623f97987667c5c1a8ed706a0a5c19fbd7067be5b65a256d228a5a87381575144555c4e154daf754a00e9519f225438e3950be0a52061bd3fd8d74f723c53a9c024dea0a9328f594c3361d30cd254c32e7530cb3b478a62d1ddf16472e9b51c49e146f65551b68c945dc58110dc3d432f1c5047cd9409487d01968b40497fd00daf73fabec8fade2f3eae124ed82893adca8ce752d7 ++
      wordBlock 26 40 0xa2bc34a8acabba2a94de8a89d6a1c043e866a0a9ef200a763ea89d2075e739ed49ccb48a7308c49cc1e7a72bdbc9c9c63a724c9d9c9302a7227ac9c785ba6feed09bebb8e6f63db9bd8d226ef2bc9ba0c966e82309b8deee6e11a49b7b2ce6dca3c9b560a26d33999b438566d0d209b276ea6c9c949b1e0166c52819af84026bb49a
theorem h4656_0 : d4656.checked b4656_0=true := by decide +kernel

def b4656_1 : List Nat := wordBlock 26 60 0xb2b2b0eca9ca2b2a0a6aca7534b28cefac867fbb210792c80cb3b118c02c43ce9b0aa4e2c25d0ab02654ac04d24b00a18ec0024caf5fc02bb6f1aadd3d3ab04d04ac0a66ab000d6abf3ac2afa899abe4a56adcc2fab69862ad0fdcab15122ac2feaaaf8ef2abaee4aae62d2ab88cdaa8aadea9de89a9ba3e2a6c374a981f82a526c8a8dbd32a34935a69018e937083a4b65fa911318a43b406908239a3fb0a68f0b11a3a6a168d71a0a34c3068d2572a33d7fa8ccfe7a3266f28c6767a2e193e8b20db ++
      wordBlock 26 40 0xbe66a46f9747abe5399af926c6bc39cbaeed748ba66f22e904c3b9e879ee783dab9d56e6e73e5db9c611ae6ecd5b8e7396e350b7b889702e1dab8b85a8b2e0ae98b805c02dfa674b7d893edf5c61b7cd7a2df1621b7b1572dd5269b7418eed837c1b36d992cdb633b36d5becdb53eb34186eccb9edb321f1ecc61b0b2fd0d6cae8d0
theorem h4656_1 : d4656.checked b4656_1=true := by decide +kernel

def b4656_2 : List Nat := wordBlock 26 52 0xc85905f2163b5c858e13216322c84505720f608c831f9f205f03c7c511b1ec818c777ee71d09bbc73bbbf1cce34c724dc71c6d5ac70dcbf1abe4ec689d2718d47dc62213f180b24c5b125f169e82c59e1a716077dc453bd30f3f0ec2c7d0b0703a1c19e127064a28c18e853062c1bc17e7d705d3dec0768a701b412c02d9e300b5b4c02d54b00b48ec005476ffda5abfed10eff7e18bf814defd6e32bf59ebefc1578bedf9cef9e56b
theorem h4656_2 : d4656.checked b4656_2=true := by decide +kernel

def bad4656 : List Nat := (b4656_0 ++ (b4656_1 ++ b4656_2))
theorem ok4656 : d4656.checked bad4656=true :=
  (PointBits.Chart.checked_append _ h4656_0 (PointBits.Chart.checked_append _ h4656_1 h4656_2))

def codes4662 : Array Nat := (wordBlock 8 60 0xe3a10000e3a10000a1e30000a1e30000a1000000a10000000000000000000000e3a10000e3a10000a1e30000a1e30000a1000000a1000000 ++
      wordBlock 8 4 0x0).toArray
def d4662 : Chart :=
  let commands : Array Action := #[.empty, .directed .zero (.low 4), .directed (.low 1) (.low 5)]
  ⟨[.tip,.tip,.run,.mark,.mark,.run],[2,14,49,14,14,49],(wordBlock 2 60 0x9090606040400000909060604040 ++
      wordBlock 2 4 0x0).toArray.map (fun i => commands[i]!)⟩

def b4662_0 : List Nat := wordBlock 24 27 0xc7ea00c66f97c5a700c5817cc52a34c1df37c12f50c123a3be8e21bca142b76fddb2f1ecb25469b21f64b1e3ddaf2af0ab4b96a4b5955e67e458453154593b504c324bee59477c69456c873ce9873beaf7
theorem h4662_0 : d4662.checked b4662_0=true := by decide +kernel

def bad4662 : List Nat := b4662_0
theorem ok4662 : d4662.checked bad4662=true :=
  h4662_0

end Seven.GateBits.Sparsebeta1betaPlan284
