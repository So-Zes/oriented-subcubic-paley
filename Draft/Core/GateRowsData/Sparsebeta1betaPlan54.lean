module

public import Draft.Core.GatePointBits
public import Draft.Core.GateChunkBits

@[expose] public section

/-! # Single-request tests for the signed exterior colours -/

namespace Seven.GateBits.Sparsebeta1betaPlan54

open GateTable PointBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def codes988 : Array Nat := (wordBlock 8 60 0xe300e300000000000000e300000000000000e30000000000000000000000c1e3000000000000c1e3000000000000c100000000000000c100 ++
      wordBlock 8 60 0xd000000000000000000000087000000000000008700000000870000c100000000870000c1000000c100c100c1000000c100c100c100e300e300 ++
      wordBlock 8 8 0xd0000000000).toArray
def d988 : Chart :=
  let commands : Array Action := #[.empty, .directed .zero (.low 5), .directed (.low 1) (.low 6), .directed (.high 3) (.low 3), .directed (.low 5) .zero]
  ⟨[.tip,.tip,.mark,.run,.mark,.mark,.mark],[2,14,14,49,14,14,14],(wordBlock 3 60 0x41000001000001000000000a00000a000008000008 ++
      wordBlock 3 60 0x20000000018000018003008003008008208008208410 ++
      wordBlock 3 8 0x20000).toArray.map (fun i => commands[i]!)⟩

def b988_0 : List Nat := wordBlock 26 60 0xc5e2e1b10b50fc2db6b6fa1e5dbc22a5aeeca0ab065d62ba7f25adbe13e4dc80391056b24197fe8c7e8362aea1289eae0e1f9ea08558482144dfa83966f20e2c8e838a3220aa1f2824289608250e81cbf99f850e97c856c9ec494579d83f5db93b776c6555d559bd753a2c1d3d88674552f5d14ffb7450ba9cf8f6f713df89bf110e6fb5039b8084e6d31671b48d4a6cc9b11b2dd366cb0c71b2c0ec6894af5a211b96863ea8c8a2092a58e6c8cab541d03bd06cae4b156ee0c3b13720ccf6d81eb8b8
theorem h988_0 : d988.checked b988_0=true := by decide +kernel

def bad988 : List Nat := b988_0
theorem ok988 : d988.checked bad988=true :=
  h988_0

def codes992 : Array Nat := (wordBlock 8 60 0xa9000000a9000000a90000c1c16500c1c16500c1c16500c1c1656500e3e36500e3e36500e3e36500e3e3c100c100c100c100c100c100c100c100 ++
      wordBlock 8 4 0xa900).toArray
def d992 : Chart :=
  let commands : Array Action := #[.empty, .directed .zero (.low 4), .directed (.low 1) (.low 5), .directed (.high 2) (.low 2), .directed (.high 3) (.low 3)]
  ⟨[.tip,.tip,.run,.run,.mark,.mark],[2,14,49,49,14,14],(wordBlock 3 60 0x2002002004b04b04b04b612612612612208208208208 ++
      wordBlock 3 4 0x20).toArray.map (fun i => commands[i]!)⟩

def b992_0 : List Nat := wordBlock 24 60 0xac1135aac50caac3fea4f4fba4e2f1a204a9953a4095393294fb5293ec1d93a11293044992e57e9223dc919c718fcb968f6a2f8f3c958ef9a38d765f8c79dd8c72ce8bd6df8b40c589d89d88c5da8829e187ded985161284f064844750810da780fb9d80dc5e7fd3ea7fae667f72f87ea99c7cc01b7bebe17abfb778fc4f7865f976ef1176c98d746a9b72598b720e2f71c3787152ec70967c511a4241c1d83dacc51e587a12c66f09661a04acd302d9bb0205d0 ++
      wordBlock 24 6 0xc8dc4fc04ecab92194b78f75b78866b05a22
theorem h992_0 : d992.checked b992_0=true := by decide +kernel

def bad992 : List Nat := b992_0
theorem ok992 : d992.checked bad992=true :=
  h992_0

def codes994 : Array Nat := (wordBlock 8 60 0xe300a900e300e3000000a900e3000000e300a900e300e30000000000c1e3000000000000c1e3c100c1000000c1e3000000000000c1e3c100c100 ++
      wordBlock 8 60 0xd0000000d00e300a900e3000d0000000d0000000d0000e3c1000000c18b00e3c18bc1e3c18b00e3c1000000c18b00e3c18bc1e3c18ba900e300 ++
      wordBlock 8 8 0xe300a900e3000d00).toArray
def d994 : Chart :=
  let commands : Array Action := #[.empty, .directed .zero (.low 5), .directed (.low 1) (.low 6), .directed (.high 4) (.low 4), .directed (.low 4) (.high 4), .directed (.low 5) .zero]
  ⟨[.tip,.tip,.mark,.mark,.run,.mark,.mark],[2,14,14,14,49,14,14],(wordBlock 3 60 0x1061040061001061040000a00000a20800a00000a208 ++
      wordBlock 3 60 0x2802841842802802808800c08c28c08800c08c28c610 ++
      wordBlock 3 8 0x418428).toArray.map (fun i => commands[i]!)⟩

def b994_0 : List Nat := wordBlock 25 60 0xd37b816934e3b465bb3a12ce9d09291e839c7f41c679a0c27dd058bc670947f38487f9aadf7cd567de6a0e533056fd982860cb73a8e59a53b2ccc4595bb77cadd0ce53697f29b1939485fbc80fd8e386e4313ba7b87f589bdcdc0dc586b6e20d236f4461b69ccf594497673e41f33c5d89893f64bec312530780c778f4638188ad184e5653e12ae64715494b42a0f66d3b007e9c091749dcb59ae0eb4d5655e62685f3040559798d7c3931f21ad6c90d35d5063d2082c220a152fed ++
      wordBlock 25 40 0xe517bdf26bc1792d291c9688ce4444272220c38f9939c7a718dfbb096fdd8337caca1be472edf236d6f919bf7c87fdbd7f11debd97ef58dcb6e794db7380adb9ba56d3db936808afb3fedfd9ff6e6ccd2d36645d1b31f44d98c7d6c81c0364035bb1f71fd8fb65ec7d2bb5ad9bdad0873d589816abe9b3520b8fa7484f
theorem h994_0 : d994.checked b994_0=true := by decide +kernel

def b994_1 : List Nat := wordBlock 26 60 0x7fd6081fee5cb7f2cc2dfbd21d7e90895fa1ca17e61a45f9610d7df21c9f7c49d7dd4f2df716df7c6eeb9f193bd7c62415f0eaaa7c335c5f0cbb1797f365e54da47953579e54c2779216c5e45adf787b3fde1e632784c6c5e1316b783037de075d7779abc1de6aeb76c2e35db0b4776c283ddb04b676c00e9da57787695441da45be7566ef1d4e2677535f65d4d7d37509a1dd424947507ce1d412a47431fddd0c7b17430a79d0be22742dfc5cdf81f737d10dcded6772dc4d5ca967a72a5899ca95bf ++
      wordBlock 26 40 0x870d38e1b141a86a5b5a1a96ac86a4f3a1a3302867757a148706851f6b2146f30851bc1a146c268504052140934850211a0e5f5e83958120e49f683911fa0e44548272e4a09c93d826d88a08a913820b372082cd7820735a07c7fb81ef50e07ac1b81ea7660453ae810b8aa03981a80dca5a02daae80461fa00cd7f80335e60013b4
theorem h994_1 : d994.checked b994_1=true := by decide +kernel

def b994_2 : List Nat := wordBlock 26 60 0x961f3da580c6a95d435a56d7b195871c654ca7694d4d3a52dcb494a46b251658c9446a1250b00a942c01650481193f5e164eedda937a3ea4de1509361c524d000e907d3a2419fb190629064133f89046fce4119b58f7dc5e3d15ff8e86e4e3985838e4e9ee38a46b8df980e3775778dc13ae36945f8d7630635c23f8d708f234f7a98d12c5e33b5058cd12fe3140178c4adba306f868c14442278e9589b922626df2d89832d625fe15897f4d6213e06884af4e20bb71882ed1e204abb87f68be1c34ed ++
      wordBlock 26 40 0xc3fa5870d9390c2f3c63026e1bbd36ee2f35ab2bb5c936ed32bbbb4cad6e65132b90cf9add81ceb72b016dca770b68078ac2d905ad887c6b621ecad66a02b4e4a7ad053d6ae915aaa211faa40c80a8ec912a39f22a89735a93bfe3a2677ce8761eda1ad0be8697dc9fd6f6e6aa8dd9aa9d6e6a9d8e9aa73366a9a609aa5d5658c7fe
theorem h994_2 : d994.checked b994_2=true := by decide +kernel

def b994_3 : List Nat := wordBlock 26 3 0x31b1a76c40193b0fe964
theorem h994_3 : d994.checked b994_3=true := by decide +kernel

def bad994 : List Nat := ((b994_0 ++ b994_1) ++ (b994_2 ++ b994_3))
theorem ok994 : d994.checked bad994=true :=
  (PointBits.Chart.checked_append _ (PointBits.Chart.checked_append _ h994_0 h994_1) (PointBits.Chart.checked_append _ h994_2 h994_3))

def codes996 : Array Nat := (wordBlock 8 60 0xe3000000e3000000e30000000000c1000000c1000000c1000000c10000000000000000000000000000000000000000e3000000e3000000e3000000e3 ++
      wordBlock 8 4 0xe3000000).toArray
def d996 : Chart :=
  let commands : Array Action := #[.directed (.low 1) (.low 5), .empty, .directed .zero (.low 4)]
  ⟨[.tip,.tip,.run,.run,.mark,.mark],[2,14,49,49,14,14],(wordBlock 2 60 0x151515595959595555555554545454 ++
      wordBlock 2 4 0x15).toArray.map (fun i => commands[i]!)⟩

def b996_0 : List Nat := wordBlock 24 42 0xb7d771a7eaa69f70c59537b095183d94a1a093e60c92e5818ff7318ef9a98c6fc38c30dd8a3d0789cc7b891d09849c318499e48496d48489d08488fe847d90810ced8069ff7fd3ef7cccf97ca7757a425778be0778bc7f78ac6878a5b178a33b789d1b7246da72424072409c723ce4723c207229c01fd3231396270d626a
theorem h996_0 : d996.checked b996_0=true := by decide +kernel

def bad996 : List Nat := b996_0
theorem ok996 : d996.checked bad996=true :=
  h996_0

def codes1003 : Array Nat := (wordBlock 8 60 0x0 ++
      wordBlock 8 60 0xa100000000000000a1000000000000000000 ++
      wordBlock 8 8 0x0).toArray
def d1003 : Chart :=
  let commands : Array Action := #[.empty, .directed .zero (.low 5)]
  ⟨[.tip,.tip,.mark,.mark,.mark,.mark,.mark],[2,14,14,14,14,14,14],(wordBlock 1 60 0x0 ++
      wordBlock 1 60 0x20200 ++
      wordBlock 1 8 0x0).toArray.map (fun i => commands[i]!)⟩

def b1003_0 : List Nat := wordBlock 24 6 0x9b66419b2fd68b7269895800823b76818398
theorem h1003_0 : d1003.checked b1003_0=true := by decide +kernel

def bad1003 : List Nat := b1003_0
theorem ok1003 : d1003.checked bad1003=true :=
  h1003_0

def codes1004 : Array Nat := (wordBlock 8 60 0xe30000000000000000000000e3000000e3000000e3000000e3000000c1000000c1000000c1e30000c1e3000000e3000000e30000c1e30000c1e3 ++
      wordBlock 8 60 0xe3006500e30065000000000000000000e3006500e3006500c100c165c100c165c1e32f0dc1e32f0dc100c100c100c10000006565000065650000e300 ++
      wordBlock 8 8 0xe30065c1e30065c1).toArray
def d1004 : Chart :=
  let commands : Array Action := #[.directed (.low 1) (.low 6), .directed .zero (.low 5), .empty, .directed (.high 2) (.low 2), .directed (.low 5) .zero, .directed (.low 6) (.low 1)]
  ⟨[.tip,.tip,.run,.mark,.mark,.mark,.mark],[2,14,49,14,14,14,14],(wordBlock 3 60 0x48249249248248248248248a48a488488490490488488 ++
      wordBlock 3 60 0x9a09a49249209a09a28b28b22c22c28a28a49b49b482 ++
      wordBlock 3 8 0x99099).toArray.map (fun i => commands[i]!)⟩

def b1004_0 : List Nat := wordBlock 25 60 0x6106d230824317c6734bcb1b75bd17eacd4901573c36a2115b4f26b6279266131b3a2964e4944980b215cf590ab0a084c17d425ece20e4f40f674447784d03b9aa61dc5420decc726f63ed36818e9a14d94be39045e09cb2a8258929b2b4943ece49e9c1227653912fb0c84c6e0425ece20e64e8f715ec5ac99a2c924212af5e8946a644a1f6e24cec8124bd708da82046c4a8210eb50dcb1f869ab6c3023ce164e4609fbbb84ad33c1fbb6e0f458805dc34828046c1029640710a8 ++
      wordBlock 25 40 0xe324657174feb8ba4e5c5ce4ae2e6df717314b8b9595c5cabee28aab6fc045b7e01a1bee0d2de09406badd4f5b800fadb6d7d6db68eaf2417544c3ba8828dd43d72ea1eb8350c7d5a60badd113e06887733443b93a14f15d05c82679364f310849948b67c9c003e4b495b21f5598ce03cb77e9659b213276cdf32f17a9
theorem h1004_0 : d1004.checked b1004_0=true := by decide +kernel

def b1004_1 : List Nat := wordBlock 26 60 0x87b6fee1edbee87a905e1c329286e735a1b9c8286d9b3a12ae6984ab65e12acd480a53ce027f8d809fe0e025f658097d6e0229c38089af60225ef8088e8e022225808886dfd813c7f604b9fd80f67f603a1fd80167f5f841fd7dbc7e1d8f9f84fda7e123edf840a67dea941f6e36a7d7e795f5f6d57d7d535f5f23d7d59279f560d07b7b711e772b379dca25e7322b796c165e0c5a67830cc1e0c26276af279d8fd9a762ab39d8a7be76298d9d8a4067628ec9d8a3267628c71c9ddae7277029c9da92 ++
      wordBlock 26 40 0x93079924c1e1e925af8a3cc6878f312763cc4658f311263cc4118f30c1e3cc27b8e7f9ce39c0538e2dace38b5e58e1f39e383c978e0792e3818318dbd80a36f47a8dbb96a36ecd28cce1e62f0a088bbfd562eff508bb54d22ed4708bb4bb62ed1608bb42862ed09c8bb26f62ec9b887d01fe1ee09387b7f3e1eddbb87b75d61edcbf
theorem h1004_1 : d1004.checked b1004_1=true := by decide +kernel

def b1004_2 : List Nat := wordBlock 26 58 0xc8f9e2f1dc08ec6fcc9f1b87f7c6a709f1a5723c6367df1178e6c099eb6fe1892be7d0baf233d6bc7ce1af066eebbf437aef973ab943446db3200b2be6cebfb354af0e7cebbb953aee0eeebb0dd3aebabbeb67eb3ab9f46eabc252a47544684fe1c96c309a5a67c29691e6a5a159e96834d6597ec8965f812597af4965e8c2591b5096150ce5851ec95743ea55d0f4956c3325590aa956429255707c955befa556e30955afaa556be4955a6624c24bc93092824c243093090524c22d2
theorem h1004_2 : d1004.checked b1004_2=true := by decide +kernel

def bad1004 : List Nat := (b1004_0 ++ (b1004_1 ++ b1004_2))
theorem ok1004 : d1004.checked bad1004=true :=
  (PointBits.Chart.checked_append _ h1004_0 (PointBits.Chart.checked_append _ h1004_1 h1004_2))

def codes1006 : Array Nat := (wordBlock 8 60 0xe3000000e3000000e3000000e3000000e3000000e3000000e3000000e3e30000c1e30000e3e30000c1e30000c100c100c1e30000c100c100c1e3 ++
      wordBlock 8 60 0xe3008787e300690000008700e300870000008700e300870000008787c1e3c10d00008787c1e3c10d0000c100c100c1000000c100c100c1000000e300 ++
      wordBlock 8 8 0xe3008787e3006900).toArray
def d1006 : Chart :=
  let commands : Array Action := #[.directed (.low 1) (.low 6), .directed .zero (.low 5), .empty, .directed (.low 5) .zero, .directed (.high 3) (.low 3), .directed (.low 3) (.high 3)]
  ⟨[.tip,.tip,.mark,.run,.mark,.mark,.mark],[2,14,14,49,14,14,14],(wordBlock 3 60 0x48248248248248248248248048848048848a28848a288 ++
      wordBlock 3 60 0xa40aa4a20a24a20a24a420b4a420b48a28a48a28a482 ++
      wordBlock 3 8 0xa40aa).toArray.map (fun i => commands[i]!)⟩

def b1006_0 : List Nat := wordBlock 25 60 0x56e610ab65a2559f4e4ac82e955be80aaa749d553826a983c950a774a74d1e53a411a9a736b4d192ca598b1d29ff3290dfb6484a57240974d200b568fab53441e029f6e350f3bea679b2263a00341cfd6f4e7eb606f69e837b3531bc7bb8d658e0691f3831d85d983a960c1850e5edd202e925a973cbd4b033ca56f6282b75b815a8af4ac82f052a56e2389ff9112408885f823b2f021d82160ec108871767c2a5ec41527b908ed38c3d41f81e8b980f45c603668dc157fd006d27b ++
      wordBlock 25 40 0xaca0b7564affa9332bf498ad6a4bc3ad1a290685755f2cd4d9963844ca842f24c97c5260883906236c8038d63fc6ab100718868c72425f27612a50d09495279a5dfbc27d7de10f52f05d8b7646fcb5ac541a7c80cd00b4763d5c230e4451842002c20e0e60bd06ae7e3fd73b648b6ecf05993aa2cc75795e19c8addb8a
theorem h1006_0 : d1006.checked b1006_0=true := by decide +kernel

def b1006_1 : List Nat := wordBlock 25 60 0xe4a79d71b80cb8d9585bf1384df88f06fc3b7b7e1d31bcfff0dc739b6e39bc3701225b72caedb96346dad9f369900db4c7fada4b136d250536927b5b44ceed9fead6cedb7b65cb57b2c274d95ee9e89c29b44e0c1a207dfd103a9e85ee6f42f68f9c289fcda9ebe6d2787367fdd9b3fe9cbf19965f6e3b2fb71197c557cba76a658847b2c1a7396040bcb0200e570b6706fb2b82fc33c0b7dbe0096f2f8beaf76bc26bb58b75d9999acc9ec7646d27b1b52e581440abefe795aa326 ++
      wordBlock 25 40 0xf625c77b11c7fd88e3bec471af6238afac8b33d60cc3e4c486f0dec6786f60bc371e9e1b8eaee4289f7168cfb73147db955bedca59f6e5227b1d633d776d7eae8567556333aab185d4fe16ea787b753c35ba96a3dd41cfee8a985f453cb3a2922bcf90f7e7a2b1f3d14e79ba5a7cdd2a9e56d1d7255bbb92adc5c94f46
theorem h1006_1 : d1006.checked b1006_1=true := by decide +kernel

def b1006_2 : List Nat := wordBlock 26 60 0x9105aa243e81690f40b64217f18de76ba3115df8c457463115998c4562e3113af8ac6cfe2aee198abb7ae2aec0f8abb03a2aec0a8abb0262a59b18a9234626e9398969dee20a20d8828802209e3988278b21a5af3860e256182ddd85148521451428513fca144f9e8453ea60e60a8838a6320e273883067fe0aa502828376a0a0d86824c25a093042824418a09101b823a43e08c7898208e5608238881ef7420772c880d4b85f89b287e26c31f89ae27e26a71f896667c94d71ee0da27b155f5ec4b9b ++
      wordBlock 26 40 0xaea257aba7fe9ae9fa9eb9a163adbed7eb663e0ad5227eb547dbad4fdbeb53eaba7727b29dc48ba69158a99ce42a63b4aa98ed00a62b5968147339f6abce7da5919efa37e7b87cb9e8428e7a105d9922f6a60e66697cf03e57c81493972ca4e5c88939717a4e5c34939630a479eba910b856441a4a91068c24416b19105aba4416ab
theorem h1006_2 : d1006.checked b1006_2=true := by decide +kernel

def b1006_3 : List Nat := wordBlock 26 45 0x31ef6e7c6ea11f1b881fc464eaf10b5d3c352a3b0d4906c350b9b0d415ec2e407f0b86f2c2e06f70b6f35c2db13f0b28efc26c71f025d3bc094a0efca0cebcfda8af3f456bcfbefaf3ecaebc2369af08d36bc211e6f07218bc1b446effbbebbc6a9aeecb92bb9ff3ed81d67b5d11dad65b37b596b8ed3ce75b47f762d1f879b110fcec3b87eb0e8c3abb6393aeae242ba8e79
theorem h1006_3 : d1006.checked b1006_3=true := by decide +kernel

def bad1006 : List Nat := ((b1006_0 ++ b1006_1) ++ (b1006_2 ++ b1006_3))
theorem ok1006 : d1006.checked bad1006=true :=
  (PointBits.Chart.checked_append _ (PointBits.Chart.checked_append _ h1006_0 h1006_1) (PointBits.Chart.checked_append _ h1006_2 h1006_3))

def codes1009 : Array Nat := (wordBlock 8 60 0xc300000000000000c300000000000000000000000000000000000000000000000000000000000000000000000000 ++
      wordBlock 8 60 0xb00000000a10000000000000000000000000000000000000000000000 ++
      wordBlock 8 8 0x0).toArray
def d1009 : Chart :=
  let commands : Array Action := #[.empty, .directed (.low 1) (.low 6), .directed .zero (.low 5), .directed (.low 5) .zero]
  ⟨[.tip,.tip,.mark,.mark,.mark,.mark,.mark],[2,14,14,14,14,14,14],(wordBlock 2 60 0x40004000000000000000000 ++
      wordBlock 2 60 0x300800000000000 ++
      wordBlock 2 8 0x0).toArray.map (fun i => commands[i]!)⟩

def b1009_0 : List Nat := wordBlock 24 12 0xe0162fd63eafc65eae98566098161087f5c1878a917fa0227f6a8a31af96299c3f192588
theorem h1009_0 : d1009.checked b1009_0=true := by decide +kernel

def bad1009 : List Nat := b1009_0
theorem ok1009 : d1009.checked bad1009=true :=
  h1009_0

def codes1010 : Array Nat := (wordBlock 8 60 0xe3000000e30000000000000000000000000000000000c100c100c100c100000000000000000000000000000000000000000000000000 ++
      wordBlock 8 60 0xc1006547c10065470000000000000000e3000d65e3000d65c100c165c100c165c1e3c147c1e3c1470000c1000000c1000000c1000000c10000000000 ++
      wordBlock 8 8 0xe3000000e30000).toArray
def d1010 : Chart :=
  let commands : Array Action := #[.empty, .directed .zero (.low 5), .directed (.low 1) (.low 6), .directed (.low 2) (.high 2), .directed (.high 2) (.low 2), .directed (.low 5) .zero]
  ⟨[.tip,.tip,.run,.mark,.mark,.mark,.mark],[2,14,49,14,14,14,14],(wordBlock 3 60 0x10010000000000000208208000000000000000000 ++
      wordBlock 3 60 0x22322300000042c42c20c20c28b28b008008008008000 ++
      wordBlock 3 8 0x80080).toArray.map (fun i => commands[i]!)⟩

def b1010_0 : List Nat := wordBlock 26 60 0x7dc6fb5f32c5d7c04dcdeb2d157ac33b5eaecc57ab3275e9a07d79e4a8de77d3379d9fede767ef79d742de74df379c9dcde5e5ba75a7ee1d5bc817466385c245a46fcda49bf2bda6fbd909bed6366fb58c1bec3d66fad7c9bc52e26d80121b4ad3a6b6d4cdab5e996a1b51da7e4d2687f349a0f1ad521d99145a8c54f09c5117225841e1205029e283f9e084f8dc1f3976604c51196291539c84b4f7210845c7b89c218a2e0044462a10a00d03e12cf0b6cea4235038088a36812bf1702e5e9c0829a4 ++
      wordBlock 26 40 0x9045d6e3f8ac38fe002e3f552b8fd29ce3cbbb38e10cee37aa0d8d0980630683b8bca2b62f1df58bba1762ea80d8adc0b62755bd88dee7623460588c977623106d88a3f361c52bc86f72da1bb1d686e1d9a1b875c86dc61a1b58b286d457a1903f2859c02610c76a80a1cd60271c58094676021c058060621fd6ad07ed84f5f853a5
theorem h1010_0 : d1010.checked b1010_0=true := by decide +kernel

def b1010_1 : List Nat := wordBlock 26 41 0x31f7741c747bf31a70ffc62a10717edffc53fe8b123cabc48f07f0df6c9c332acf06e296c14816afc15a3bf0553ef93c6cbe29966f70f0abd2db42f053e6bbf17fecde4efb32e326c8a91cb204c5ac524b3b123aa2bc1e39aebe03ab6dde4adb767a5a228995fcf2e55e5a6956eb1a557a76955693a542ab093f268e4bf7e492789d6437a53
theorem h1010_1 : d1010.checked b1010_1=true := by decide +kernel

def bad1010 : List Nat := (b1010_0 ++ b1010_1)
theorem ok1010 : d1010.checked bad1010=true :=
  (PointBits.Chart.checked_append _ h1010_0 h1010_1)

end Seven.GateBits.Sparsebeta1betaPlan54
