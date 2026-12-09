module

public import Draft.Core.GatePointBits
public import Draft.Core.GateChunkBits

@[expose] public section

/-! # Single-request tests for the signed exterior colours -/

namespace Seven.GateBits.Sparsebeta1betaPlan56

open GateTable PointBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def codes1038 : Array Nat := (wordBlock 8 60 0xe3e3000000e3000000e3000000e30000e3e3000000e3000000e3000000c100c100c1e300000000000000000000c100c100c1e30000000000000000 ++
      wordBlock 8 60 0xe3c1a9c1e30000000000a9a9000000a9e3c1a9c1e3000000c100c10dc100c100c100c1000000c100c100c10dc100c100c100c1000000c1000000e300 ++
      wordBlock 8 8 0xa9a9000000a9).toArray
def d1038 : Chart :=
  let commands : Array Action := #[.empty, .directed (.low 1) (.low 6), .directed .zero (.low 5), .directed (.low 5) .zero, .directed (.high 4) (.low 4)]
  ⟨[.tip,.tip,.mark,.mark,.run,.mark,.mark],[2,14,14,14,49,14,14],(wordBlock 3 60 0x48008008008048008008010411000000010411000000 ++
      wordBlock 3 60 0x2a22000240042a2200413410410010413410410010008 ++
      wordBlock 3 8 0x24004).toArray.map (fun i => commands[i]!)⟩

def b1038_0 : List Nat := wordBlock 25 60 0xce2f0ae7138072f9ec797c4abcb09b1658381b09763767cddcaa99d6d155dbe5c27df1d7e7c841e8fbea2195d258f0c60b0f630525b18261d8c1186c607ff63039db1819dd85f2a4b5ba245705cfa95098d4a833ea540db52a00ba94fd4d4a7d1ea53dcb5014aca4c052d219f5e87b25f4346342188550e8581e71e7ad38f3749c79894e3cac271e49d38f1ec9c78c54d1818c5be6c52bc4a914aefa096f6fa4ad5671d990b8df35d86940ee33ca4f0f0e4706d37e431b7ba14d854 ++
      wordBlock 25 40 0xdd5abe6ea6ac368a5bfb44f0bd982eb6ca03ab6371d9aece29d759016bab29b5cf1b9ae287bd6eeb9eb6dfbf5b2f8dad97c3d6b673eb5b24f59234dac719fd629c9eb1236f58178babdb8fd5c843ead40d756a05faafa77d57d18ea2b597513aa3a83dbbd40988e9f608b4f653da7a28dd3d14469c723b4dee15a6f6e0
theorem h1038_0 : d1038.checked b1038_0=true := by decide +kernel

def b1038_1 : List Nat := wordBlock 26 60 0x7f103f1fb3a8a7ec5371fac9d47e8e72df9a4157e562e5f94e397c1ea15e61a1d7975a65e4dac8792aaa1e484fa777ff0dddefaf7733a2ddc383576fcd3ddbde0976e4e65db92d576e4845db8fc576db5c1dafcf176a0725da670b7690575da1bd975f4afdd57a7d755e0c5d3e70074ef6add3ad97746c2b5d0266f72bfda1caed587295e51c9ec5672704f9c704cc71ba801c6599f718390dbf0dca6fb3681bec2cc6fa81cdbe9faf6fa758dbe9bdb6f94901be077e6f80931bde1b46f5c4a1bcad44 ++
      wordBlock 26 40 0x8cbe3e63262a38c8f47e2d88df86d3a8a1ac245869de6e1a2c3f86744fe1956b0865455217f51e85f3dc215531e854cc42152da68526dd21499288525e821496dc851c84a145cda851338a14018684ed9fa132f0884ca6b20f0f5c838a1020cf74c8211b2208423081cb43603e25d80f1d9e03970180db1660346ab80cc445fc8c04
theorem h1038_1 : d1038.checked b1038_1=true := by decide +kernel

def b1038_2 : List Nat := wordBlock 26 60 0xabe7422af876eab07c4aabd3b6aae637aaa14e5aa72626a2c7c0a44041690db57a3560168d3d0fa3432a68ce201a32f14e8ca6b9a2b5f6e8ab22da2a9e0e8001ab9cac00e7264a79b881426dfaa29b1af726bd5869adff1e6b67709ac2e0264e93498455125f3b2f960014a57e55c95ed3da578a4e95d9282574f0695be8a256899c957cf8255a88495449d252ebd4946fffe5129a994452a64ca36e8e8685238c89d8e28bbe389daf8dcb34e3711dd8db85de36b6cf8da4486367b878d0934e33ff4f ++
      wordBlock 26 40 0xc637adf18935bc5ad0ff161de9c5567ff0a8231c1992c3061954c13aba2fe1663bf60036f9a1a6be5efe2f70d55bbee762e9922fba3ef66e79da3b9e0ab6e75247b9c9e7ee701f1b9bb15edf4f56b7c91a2deb900b6745f2cacb29b28d34ec865eeb210102c7d29fb028cfec057e3ae8259eb94da6ac0e2eab01dc4abfb57aafc2b6
theorem h1038_2 : d1038.checked b1038_2=true := by decide +kernel

def b1038_3 : List Nat := wordBlock 26 3 0x3240d20c72098b1c5cb4
theorem h1038_3 : d1038.checked b1038_3=true := by decide +kernel

def bad1038 : List Nat := ((b1038_0 ++ b1038_1) ++ (b1038_2 ++ b1038_3))
theorem ok1038 : d1038.checked bad1038=true :=
  (PointBits.Chart.checked_append _ (PointBits.Chart.checked_append _ h1038_0 h1038_1) (PointBits.Chart.checked_append _ h1038_2 h1038_3))

def codes1044 : Array Nat := (wordBlock 8 60 0x65c1000065c1000065c1c1e3c100c1e3c100c1e3c100c1e3c100e300e3c1e300e3c1e300e3c1e300e3c10000c1000000c1000000c1000000c100 ++
      wordBlock 8 4 0x65c1).toArray
def d1044 : Chart :=
  let commands : Array Action := #[.empty, .directed .zero (.low 4), .directed (.low 1) (.low 5), .directed (.high 2) (.low 2)]
  ⟨[.tip,.tip,.run,.run,.mark,.mark],[2,14,49,49,14,14],(wordBlock 2 60 0xd0d0d646464648989898904040404 ++
      wordBlock 2 4 0xd).toArray.map (fun i => commands[i]!)⟩

def b1044_0 : List Nat := wordBlock 24 60 0x966c44941e879407119384e992862192798d91579a9156ac913cce906a5d8f11b58dd7b28d1b258d0e678ab7178ab53b8aa7038a1dab8a0e858901bf85f03285ecdc85d56685ccbe82640f8023d47e9c737e991d7e7c4b7d8f9f7c68c47c4a787c1d317c16e77b11fd771fcb75c7af75c25375c07775b06f6dd6a46dbb4a6dba5c6dab366d9f965353f1434f693acc542e7a822ab05d2347bf21292420efc91ae78e11b98410a7b6108d890cf76a08da0808472a ++
      wordBlock 24 6 0xb5241da991dda031cc9d982b9c2a169a34c2
theorem h1044_0 : d1044.checked b1044_0=true := by decide +kernel

def bad1044 : List Nat := b1044_0
theorem ok1044 : d1044.checked bad1044=true :=
  h1044_0

def codes1057 : Array Nat := (wordBlock 8 60 0x810981c3810981c300000000000000000000000081000000 ++
      wordBlock 8 60 0x81c30000000000000000000081c381090000000000000000000000000000000000000000 ++
      wordBlock 8 8 0x81c3000000000000).toArray
def d1057 : Chart :=
  let commands : Array Action := #[.empty, .directed .zero (.low 4), .directed (.low 1) (.low 6), .directed (.low 4) .zero]
  ⟨[.tip,.tip,.mark,.mark,.mark,.mark,.mark],[2,14,14,14,14,14,14],(wordBlock 2 60 0x767600000040 ++
      wordBlock 2 60 0x600000670000000000 ++
      wordBlock 2 8 0x6000).toArray.map (fun i => commands[i]!)⟩

def b1057_0 : List Nat := wordBlock 24 60 0x5a569e585ed65809f157c8c5559c45551ba152ad1952ad1652ad1052ad0c5221c15221be5221b85221b44c3ca64a0f4642da4941c3993de0a53ddf013dde2f339e06339dfc31d9963170a631709c314e3e2a3ba929a4b629a4b02924f929195e291958247478216fd9216fcc20e48120e4741aff6619d1e919d1dd18d20618bb3918bb2d12ca8412ca7a123cf1109d24109d1a0b569409682809681c08517808516c07d22d0719ba05f93103955a030ae101f58d ++
      wordBlock 24 40 0x86fcb186862f868629855aa97ec7cf7ec7cc7e2f8f7d25c77d25c47d18df7566cf744dee73c42f72e0b172818d71b48f6da6356ca4ed6be2a96be2a86be29d6be29c6acbf96acbf86acbed6acbec6a0c6669943a67b422660fda64db4664db4464db3c64db3a6442f462ade662ade462addc62adda5ae1f6
theorem h1057_0 : d1057.checked b1057_0=true := by decide +kernel

def b1057_1 : List Nat := wordBlock 24 60 0xcf3687cf3684cf367fcf299fcb1b78c79718c78de8c5ca39c270fbc26f1fc142fdc083a4bff84cbfd68fbfd68ebfd68abfd689bebfdfbebfdebebfdabebfd9b99bfab99b0cb904fbb84ec7b84ec4b84ec1b84ebeb839f1b7c36fb7c36cb7c369b7c366b697e9ab5488a737efa737eaa6213fa6213aa577e8a213189f9b519f9b479e8eb89df9499df93f977b4496efec96ce2e96ce2995b77e95b779935f378f46648f465e8ebb0c8ebb068c5677871187871181 ++
      wordBlock 24 17 0xe56ff7dee7e2de6737de5f8fdc91c8d80178d6b528d6ab34d41ca1d41a9bd1c45dd0d891d0d88fd0d88cd0d887d0404fcf3689
theorem h1057_1 : d1057.checked b1057_1=true := by decide +kernel

def bad1057 : List Nat := (b1057_0 ++ b1057_1)
theorem ok1057 : d1057.checked bad1057=true :=
  (PointBits.Chart.checked_append _ h1057_0 h1057_1)

end Seven.GateBits.Sparsebeta1betaPlan56
