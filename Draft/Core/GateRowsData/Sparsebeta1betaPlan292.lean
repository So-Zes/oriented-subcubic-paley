module

public import Draft.Core.GatePointBits
public import Draft.Core.GateChunkBits

@[expose] public section

/-! # Single-request tests for the signed exterior colours -/

namespace Seven.GateBits.Sparsebeta1betaPlan292

open GateTable PointBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def codes4752 : Array Nat := (wordBlock 8 60 0x810981098109810981000000810000000000000000000000000000000000000081098109810981098100000081000000 ++
      wordBlock 8 4 0x0).toArray
def d4752 : Chart :=
  let commands : Array Action := #[.empty, .directed .zero (.low 3), .directed (.low 3) .zero]
  ⟨[.tip,.tip,.run,.mark,.mark,.run],[2,14,49,14,14,49],(wordBlock 2 60 0x666640400000000066664040 ++
      wordBlock 2 4 0x0).toArray.map (fun i => commands[i]!)⟩

def b4752_0 : List Nat := wordBlock 22 60 0x9cda8e736a09cda7e7369e9cda6e7368e9cda1e7368099625e658948d12b2344aa8a37ae28de7861d2202de77059f9c16777059c1c166a7059a1c1667705999c16626d7f09b5fc06d7ecdb5fa56d7e91aef31696409a590165ccdd8da1c63685d8da16636821765ff5d15414e82453a0893c0f046af4d1abd2433724e04f8340c7cd031b29f63ca7d8e21c12466b0219ab7c5820b1607d845dca0f0b983c2df0af10c1679b ++
      wordBlock 22 40 0xd231db3fe55ce17bf385d3c72e071a147c685171a134c684cb0ea8ac3a9f30ea73c3a9c70ea70c3a9bf0ea67c3a982e8a69b993aee64e8b99392e64dfb9932adb111b5793ec579eb15e66abe03a9cc06a7300a9cbdaa72f2a9cbbe9ff5ea6f12a9bc2fa6f0ae9bc24a3e30a865c8
theorem h4752_0 : d4752.checked b4752_0=true := by decide +kernel

def b4752_1 : List Nat := wordBlock 23 60 0x8202b102f875ffef03ffdcb7ffb88fff6fdffedf3ffdbd7ffb78fff6edffedd3ffdb97e8e2cfd1bb9f7b8ebed6687d0d2ef9844df1dc7bdcb037affeaf56a31ead45bd5a7179d3caf305ade60b53cc15179829cf27b75e198f3c0d9a769aa8ed354dda69cb9d611736af0e6d58dcd6c7b98b09723520e33dfdc67bc38cf76719ee8e06315c0c5bb818b3703150dea111b890db7120d6d848ed6e2cdac993b593266b2624d64c25a5a8434b501 ++
      wordBlock 23 40 0x9353a3257b2649ca2c913c18f42b31def563ab28c7564f8eac9b1cb01239600472bfe8e57ef1b971633aab46754f8cea9119d4fe33a9f46753d8cea7919d4ee33a9d4675398b639b13d8e623400c4152587df690fbe7219df0c33bdf8677bb0a014a11aa5420fc683d4850550b60823cc1015f
theorem h4752_1 : d4752.checked b4752_1=true := by decide +kernel

def b4752_2 : List Nat := wordBlock 23 60 0xb2f50163b12ac63635873e4b09cc15e4b2abb69a5747c2aba74b56226aac44cd56006aa29fd5453daa8a79d4d1cfa9a38f53470ea68dad4a472a8b2d550cf9aa0731540e5aa81caf4930ee9261c524c37a4986d4930d69261a524c33a498654930b69260fd2012da36c4b4642868b58ed0d81ca0cf213ec3327d605cfabe89e70bd3c4b6a72d2acda3839b46ff3380626268ecc248498042b2edc265c8c2cb1df4963bdf2a2ba651ff3c9f4d9 ++
      wordBlock 23 40 0xdbbe45b6fc536df87edbf0edb7e01b235f349b14e93625ced8cf9db19734865e690cac81f038f944b1f287e3c479c65cd5889ea30dba0e191bdc1517f82a2fb032cee01a95bfea237f3e36f9a595f13fabd884d79f7aae5b665cb6cab88695700026e00045bad3ab6795d6c5caad78d35a811a
theorem h4752_2 : d4752.checked b4752_2=true := by decide +kernel

def b4752_3 : List Nat := wordBlock 24 60 0x8d1d7a8d1d798d1d718ba4438ba42e8b53bb8b53b989e41b886adc886ada85ef5485ef3985ef3585ef2e8369ec8349fa8349e38349e08349de8349dc8268cc8243478056178055ed7f4f7b7ec0f57ec0f17dddba7dba527cd71e7c1bb07c1ba97c1b9b7c1b9a7c1b987c1b977c1b967c1b867792cc7792ca7792bd7792af7792ae772242768c0c768c0b75c8f975c8ef75c8ed75c8d1740c4373785a71ae6271ae5e6ff3fa6e9ab56e9ab46e9ab16e9aaa6e9aa6 ++
      wordBlock 24 40 0x9b7a209b79ff9b274e9b097299fb4b99fb3d99db3899b04d99b02499903098f49398d4ac98d49b9866289840a497f38196c76196063e94e1e894e1c593f90692d4b09282079282009281ff9281fe9281fd9281fa9281f29281dd91a66391a6628eb8178e67738dfe8b8d1d9b8d1d948d1d868d1d7d8d1d7b
theorem h4752_3 : d4752.checked b4752_3=true := by decide +kernel

def b4752_4 : List Nat := wordBlock 24 60 0xa8f361a8f352a8f34fa882d5a80ccaa80cc6a7ecc5a7ecb6a7ecb3a73148a73133a73132a73131a73130a7312fa7312ea7312da7312ca73125a5df89a59481a56efda54979a5260ea4b582a41f72a3d46aa3aee6a38962a38959a38957a2a860a2a859a2a852a2a84aa2a849a2a848a2a847a2a846a2a845a2a844a10983a0de87a0de85a0be7ba09b12a002eea002ec9f6ef29f6ee99f6ee79eb35c9e68549e42d09e1d4c9d16c69d16b19c0dff9c0df89bbd5e ++
      wordBlock 24 40 0xb3c607b3a083b38070b35b05b3121ab2b4dcb2b1fdb29f71b28f58b28c79b24ee3b24edcb104f0b104e0b104d1b104cdb021adaf8b9daf6619af3b16af3b0faf3b0daf3b04af1b11aef58daed009ae7f84ae5f78ad58dcad3358ad2ddeab4ba1ab261daa4505aa19f4a9d68da9d689a983e4a93e69a918e5
theorem h4752_4 : d4752.checked b4752_4=true := by decide +kernel

def b4752_5 : List Nat := wordBlock 24 60 0xc26da5c1dd1cc1dd07c0428bbff783bf6174becb63be9e23be6e2dbe6590be5ab2bdea4bbdd81dbdcf80bd979bbd9797bd9795bd978ebcbc17bcbc0ebcbbfbbcbbfabc98a7bc4d9fbc281bbc0297bbdaebbbb790bbb57bbb4704ba83c0ba38b8ba1334b9edb0b9ed93b9ed92b83313b83312b7e078b7e05bb7e05ab76fecb724e4b6695bb66954b66953b66952b66951b66950b6694fb6694eb6694db6693fb58db7b58db6b562b4b51f54b4f9d0b43693b3eb8b ++
      wordBlock 24 28 0xc84a48c824c4c804a7c7d991c78eb4c75bc7c75609c71e28c710bfc70b01c6f8a4c6d320c6ad9cc68fbfc68fabc68f9dc68f99c63d10c61f2ac58924c58901c4c5e5c3ea5dc3ea53c3ea3fc3ea3ec2b8adc2753b
theorem h4752_5 : d4752.checked b4752_5=true := by decide +kernel

def bad4752 : List Nat := ((b4752_0 ++ (b4752_1 ++ b4752_2)) ++ (b4752_3 ++ (b4752_4 ++ b4752_5)))
theorem ok4752 : d4752.checked bad4752=true :=
  (PointBits.Chart.checked_append _ (PointBits.Chart.checked_append _ h4752_0 (PointBits.Chart.checked_append _ h4752_1 h4752_2)) (PointBits.Chart.checked_append _ h4752_3 (PointBits.Chart.checked_append _ h4752_4 h4752_5)))

def codes4780 : Array Nat := (wordBlock 8 60 0xe3000700e3000700e30007a1e36107a1e36107a1e36107a1e3610700e3000700e3000700e3000700e30007a1e36107a1e36107a1e36107a1e36107 ++
      wordBlock 8 4 0xe30007).toArray
def d4780 : Chart :=
  let commands : Array Action := #[.directed (.high 3) .zero, .directed .zero (.high 3), .directed (.low 1) (.low 5), .directed .zero (.low 4), .empty]
  ⟨[.tip,.tip,.mark,.run,.mark,.run],[2,14,14,49,14,49],(wordBlock 3 60 0x8a08a08a06886886886888a08a08a08a0688688688688 ++
      wordBlock 3 4 0x8a0).toArray.map (fun i => commands[i]!)⟩

def b4780_0 : List Nat := wordBlock 24 60 0x53adec4d93a24d8e464c09b84c045c4a7fce4a7a7248f5e448f08848a2a6489d4a450b7845061c3f3f7b3f3ccd39161539158238b8ac38b786380f7937793537784036f5e736ab7435a4d835a3e334e8af34e81c34656133f50933f3e33397a032ee6d21a3f521a3f21e6a381de0501ddaf4129e39129e3711015c0f3b4c0f389e0ce6ea0ce6e90a8f3d0972050969fb0706680706660703ba0703b806484b0648470642ef0642eb055793055792054f89054f88 ++
      wordBlock 24 40 0x9e3b2a96439f96439a9640f19640ec8df71e8df71b8df1c28df1bf818a2b817f738106db8106da80fc2380fc22734b447345e86c34a26c31f4622dba6225b061aa6c61a2625f9d345f952a5f19e65f11dc5e7e1b5e73635c2afe5c28505b24625b21b4599a785997ca586184585ed65709f257074453b8a4
theorem h4780_0 : d4780.checked b4780_0=true := by decide +kernel

def b4780_1 : List Nat := wordBlock 24 41 0xc82ccec00797b92454b921a6b81db8b81b0ab75fd5b75d27b693ceb69120b52cb9b40348b4009ab3f119b3e90fb355a9ab9926ab8e6eab15d8ab0b20a92ba2a92398a88552a87a9aa80a0aa5a962a59bfca5717ea566c6a50bd5a50679a2fe9da2f941a21234a204cea1370f9feac99fe56d9e60df9e5b839e3dd8
theorem h4780_1 : d4780.checked b4780_1=true := by decide +kernel

def bad4780 : List Nat := (b4780_0 ++ b4780_1)
theorem ok4780 : d4780.checked bad4780=true :=
  (PointBits.Chart.checked_append _ h4780_0 h4780_1)

def codes4782 : Array Nat := (wordBlock 8 60 0xe3000700e3000000e3000761e3000061e3610761e3000061e3610700e3000000e3000700e3000000e3000761e3000061e3610761e3000061e36107 ++
      wordBlock 8 4 0xe30000).toArray
def d4782 : Chart :=
  let commands : Array Action := #[.directed (.high 3) .zero, .directed .zero (.high 3), .directed (.low 1) (.low 5), .empty]
  ⟨[.tip,.tip,.mark,.run,.mark,.run],[2,14,14,49,14,49],(wordBlock 2 60 0xecefec6f646f64efecefec6f646f64 ++
      wordBlock 2 4 0xef).toArray.map (fun i => commands[i]!)⟩

def b4782_0 : List Nat := wordBlock 24 57 0xba2aedba283fb40348b4009aac1c6fac11b7a5717ea566c6a381e5a37c899e60df9e5b839009b49001aa88b31b88b06d818a2b817f737a93be7a8658734b447345e86c34a26c31f462b10a62a9005f9d345f952a5d31975d2ee95709f25707444e16f14e119548f5e448f08837fc85372ec336858c35a4d834e8af33f5091e6a381de0501ddaf41d8d021d87a611015c1092c11090130f3b4c0f389e0a8f3d0972050969fb0852da084822
theorem h4782_0 : d4782.checked b4782_0=true := by decide +kernel

def bad4782 : List Nat := b4782_0
theorem ok4782 : d4782.checked bad4782=true :=
  h4782_0

end Seven.GateBits.Sparsebeta1betaPlan292
