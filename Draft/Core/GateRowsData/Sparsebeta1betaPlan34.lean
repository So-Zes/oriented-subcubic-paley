module

public import Draft.Core.GatePointBits
public import Draft.Core.GateChunkBits

@[expose] public section

/-! # Single-request tests for the signed exterior colours -/

namespace Seven.GateBits.Sparsebeta1betaPlan34

open GateTable PointBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def codes460 : Array Nat := (wordBlock 8 60 0x87000b0087a1870087000b0087a1870087000b0087a1870087000ba187a187a187a10ba187a187a187a10ba187a187a187a10ba187a187a187a10b ++
      wordBlock 8 4 0x87a187).toArray
def d460 : Chart :=
  let commands : Array Action := #[.directed (.high 4) .zero, .directed .zero (.high 4), .directed (.high 3) (.low 3), .empty]
  ⟨[.tip,.tip,.mark,.run,.run,.mark],[2,14,14,49,49,14],(wordBlock 2 60 0xece6ece6ece6ec6664666466646664 ++
      wordBlock 2 4 0xe6).toArray.map (fun i => commands[i]!)⟩

def b460_0 : List Nat := wordBlock 21 60 0xaa83a554162aa0955503ca3ea151f4d28fa4d47d18a3e8551f3f28f9dcfcf707e7a33f15e5f8ad6f9ec27cf533dc3d1eccf8f66607ae0d3d6ff9e5198f2894778beba9589d4aa8cb6e565b64b2daed96d5ac0a5c6052730290181464c0a246050b302821345ea9a2d94bccf25e641288a6832dc4196020b7c905b9081bf140df19f0ce4f7c4e7be193caec9e56bc71fdc38fe0179518bca1c390501c7f0 ++
      wordBlock 21 40 0xf9ea67cf48be10ebf0867f824a7c11e3d9e3feccc0f664b78f9d3c7ccde21e5f10ddf735f3a7005d37e6de0e0ef06cf781f7bc0c3de04c6f022b780c1bc044dd5a06eaccb732d3b993fc8471e422e715b33795c0ba58ddcb6aae5b3972597b453d5a2942cf0f36786b
theorem h460_0 : d460.checked b460_0=true := by decide +kernel

def b460_1 : List Nat := wordBlock 23 60 0x65af50c1021d8203cb03fc1607f66c0fe9581fbdb03f5e607e84be48957c904af6b7c5ed6dcba55a5741b6ae5b4d5cb662b8e1956f0c92de1845b5d24b1fa2563f3dac57d258af6caa91155520daaa3ff5547e2aa8dfd551aaaaa2f25545aca3efe947def28c3505186309b18b1362fa26b9bd4d26209a0139335c8266b664c65b098caf12f41325e80a4b043e8d7ea91afc7235f8046bee484d75509ae3a135b9426b5684d67509ac7a13581 ++
      wordBlock 23 40 0x88eb6d0f0cc61925043247685d7d10baf31fd40bbfa7b47f2528fe4a19eb5cbbd6b897619d6eb6c45d6d81bab45a75687ce3fecdc7fa8387a7d70f36ee19141c3221376e856edab8dc7f61b8fd036c0696d809ad2e235a5c38b45ab168b3d6cf25019e4993358ab66b090cc4081987f432d8d1
theorem h460_1 : d460.checked b460_1=true := by decide +kernel

def b460_2 : List Nat := wordBlock 23 60 0xc800018c3dd7170fce2e1ddc4dc6d89b832f7a1fde5922bcb1f1791c86f2389ddee69bbb105776162e8f8e5d1ee4b873d370e76edd9f6dbb3dfb4a6e16537f6bca10d79413aedad55db53ab9fce5692e1ad25a756e65eadc3753d8e8a7b1614c41ba988225195e69ff9353ff1c27f54ccfea8b9d85453b0a1a73a8c4e750a98ea7b3092da6124d4a67a294a5c9294aea50d164a1a1093c96f205eb240bc845cb458b94ff1473c628e6ac475d2 ++
      wordBlock 23 40 0xd4986ba92f43525e16a4b98d496f9a5e1f74bc29e97837d2f053a5dccb4664ae8cbcbd1977ba32ebf465c2e7ee69cfdc7f9eecf33dd896741d3ce838b9cdff339bd46664a9ccc8c798ed1731d7fe502e3ca05ab93dec327bca64dd5fc9baa3933b8f26755e4bc21c977d392b2a32564664002a
theorem h460_2 : d460.checked b460_2=true := by decide +kernel

def b460_3 : List Nat := wordBlock 24 60 0x8c2cf98c2ceb8c2cdd8b1d018b1cbb8b16818b16498aa3398aa2f3893ff7893fe98907528907288810e98810d88810848375038374cb82efcc82ef788165b881659c7df7517df7437df7357df7277df7197df70b7df6fd7df5f87dbe9e7dbe747bd43c7bd4127bc9e37bc9d57b40077b3ff97b2dfc7b2de07ae3537ae329785ad7785aad78598c75ca5175ca2773ffb873ff9c7339e77339d97212837211ff7211b96efe2b6efde56c86e76c86d96bea656bea2d ++
      wordBlock 24 40 0x9f15349dc4279dc4199d08189d07fc9c13a39c136b98ffcf98ff9797e70c97e6f0979c7f979c71935b59935b4b9349c193497893496a93495c93494e934940934932934924930af5930ae79308fe9308e291f83391f7ed91d18b91d15390b8f290b89e8c53d98c53938c2db58c2d318c2d238c2d158c2d07
theorem h460_3 : d460.checked b460_3=true := by decide +kernel

def b460_4 : List Nat := wordBlock 24 59 0xc62531c62523c5c5f9c5c5b3c3be1dc3bdd7c21595c2155dc2061cc20600bfa3adbfa367be5f02be5ed8bde66cbde642bb088fbb0881bae751bae719b8fb57b8fb49b8755bb8754db742adb7429fb6eb71b6eb63b4558fb45581b21a6ab21a40b01469b0145baf107baf106dacac07acabf9ac7b50ac7b34ab842dab83f5a96c3da96c05a8d436a8d40ca75c57a75c1fa6dbb7a6db7fa4c9bea4c9a2a3bdc6a3bdaaa1dea5a1de5fa0a9f2a0a9d69f1550
theorem h460_4 : d460.checked b460_4=true := by decide +kernel

def bad460 : List Nat := ((b460_0 ++ b460_1) ++ (b460_2 ++ (b460_3 ++ b460_4)))
theorem ok460 : d460.checked bad460=true :=
  (PointBits.Chart.checked_append _ (PointBits.Chart.checked_append _ h460_0 h460_1) (PointBits.Chart.checked_append _ h460_2 (PointBits.Chart.checked_append _ h460_3 h460_4)))

end Seven.GateBits.Sparsebeta1betaPlan34
