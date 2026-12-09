module

public import Draft.Core.GatePointBits
public import Draft.Core.GateChunkBits

@[expose] public section

/-! # Single-request tests for the signed exterior colours -/

namespace Seven.GateBits.Sparsebeta1betaPlan27

open GateTable PointBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def codes420 : Array Nat := (wordBlock 8 60 0x650065006500650065006500650065006500650065006500650065a10ba165a10ba165a165a165a165a165a10ba165a10ba165a165a165a165a165 ++
      wordBlock 8 4 0x650065).toArray
def d420 : Chart :=
  let commands : Array Action := #[.directed (.high 2) (.low 2), .directed .zero (.high 4), .directed (.high 4) .zero, .empty]
  ⟨[.tip,.tip,.run,.mark,.run,.mark],[2,14,49,14,49,14],(wordBlock 2 60 0xcccccccccccccc6464444464644444 ++
      wordBlock 2 4 0xcc).toArray.map (fun i => commands[i]!)⟩

def b420_0 : List Nat := wordBlock 22 60 0x82c51a0b10e763955d88f976192dd80ef71febdc0e107038097c3645f0d59775ae5dd68172c035cafd5674bb5517d9545e84fe9f53fa61466f9919bca3d4f74f512f3d19dcf43c9385ec8e17a433a7acce9dd2c99e8b26421ef2d07b1fc1eb2807a1e81a5a88696781a3a6068e6e19fa1067e5a19cf30673a2176f3c5dbc11764845d91316ee9c5bb9916e3e45b8eb0d68a835a0e0d5338354b20cfd7833f420ce808339e6 ++
      wordBlock 22 40 0xe619e792d4ae4b4f37e1d1df86d763c12d8ef6b342d8ccecc732dcbcc6487315adcc445f2d24ccb38672c238c36c6b0dafec2d402f86c8be1ab2de4c0b79292d4e5ab538fabe2d3a1fb2687e9fa16282858769f945e72a779ca9365886f962116465b08cde523376a895c16256e9
theorem h420_0 : d420.checked b420_0=true := by decide +kernel

def b420_1 : List Nat := wordBlock 23 60 0xa8637550c67a9ca30d39437a6dc394db8028b785d16ee1a0d0df41a1167bda44f10ae9e21253beffe77deace4d2c9c9a0533bb1e6774ecc3ff4987f952f919a5f2254bc6de978d4d2db9525b7234b28d296516d2c472e588d0cb0e06961bd51e551e36da746db4089ed9113dab21b7c6436f7085b1f90b63ba0f17a41e2d882db3f02ce9a059cc3e409a7c8118f5bf8de4d3bbc9a4d7866c4f0cd51dae813b5cf4762676ec4c45d2e07b986a3 ++
      wordBlock 23 40 0xc90bdd91626322c376442e2c885a98fa0331f3f163dcb8c7b9558f5fe31ebe76356bcc6ad5d8c546f18a86df3c4cbe787d7beaaef7d4edc29b9b8531f701bfee0378dbf0b2b7e12d6f9b5edf364dbe17bb7c2db6f2496de484d9cb5cb3968165aa3acb53958c4c0b18949618fcac31eb549c54
theorem h420_1 : d420.checked b420_1=true := by decide +kernel

def b420_2 : List Nat := wordBlock 24 60 0x942ad3914c46914c1c8ab0918ab0838a73a68a738a8a6e4a8a6e2e8a66408a66248a58da8a58be84aa2784a9fd83824d83823f8355d58355ab8223fa8223de81b3cd81b3a37e82a97e82637cffa57cff6d7cf4ed7cf4b57ce4d97ce4a17cdccf7cdc977839a778396174933674930c73eefb73eeb573a14573a0ff73576173575372860c7285b87026217025db6fdd686fdd146c99586c99046c730f6c72d769154969153b6752036751cb66718666716a64860a ++
      wordBlock 24 40 0xa52699a42043a41ffd9ffe729ffe569fe3a69fe38a9fb36a9fb34e9fa8ce9fa8a49f3dac9f3d589f04939f044d9df9a39df9799ccaa09cca4c9bc4049bc3b09a6c319a6beb99df3399df09985ef9985eb397aef097ae9c978899978853973e99973e6f944b09944afb94485b94484d943af5943ae7942ae1
theorem h420_2 : d420.checked b420_2=true := by decide +kernel

def b420_3 : List Nat := wordBlock 24 60 0xc29e07c24696c24642c0084fc00809bf8253bf820dbf4079bf406bbc61debc61b4bb67e3bb679dbb2609bb25fbba39e8ba3994b85517b854edb8325db8324fb81235b81227b80cd9b80ccbb7f4c9b7f483b7ac10b7abbcb72614b725c0afbfbfafbf95ae97e5ae97d7ae402eae4012ad9a69ad9a3fad3992ad3976ac93cdac93a3ab275dab2733a91a25a919fba8153da81505a7f267a7f22fa799eba799a5a77f2da77ef5a769a1a76993a73d29a73cffa526df ++
      wordBlock 24 9 0xc8b13cc8b0e8c65151c6510bc4ab77c4ab3fc453cec4537ac29e3f
theorem h420_3 : d420.checked b420_3=true := by decide +kernel

def bad420 : List Nat := ((b420_0 ++ b420_1) ++ (b420_2 ++ b420_3))
theorem ok420 : d420.checked bad420=true :=
  (PointBits.Chart.checked_append _ (PointBits.Chart.checked_append _ h420_0 h420_1) (PointBits.Chart.checked_append _ h420_2 h420_3))

def codes424 : Array Nat := (wordBlock 8 60 0xa187a1870000a187a187a1870000a187a187a1870000a187a187a1870000a187 ++
      wordBlock 8 4 0x0).toArray
def d424 : Chart :=
  let commands : Array Action := #[.directed (.high 3) (.low 3), .directed .zero (.high 4), .empty]
  ⟨[.tip,.tip,.mark,.run,.run,.mark],[2,14,14,49,49,14],(wordBlock 2 60 0xaaaaaaaaaaaaaa44a444a444a444a4 ++
      wordBlock 2 4 0xaa).toArray.map (fun i => commands[i]!)⟩

def b424_0 : List Nat := wordBlock 23 60 0x550bc8aa172152beb2a57c8549a3ca934414f6e5a9edaf4e247a9c488536cfba6d9db45b8b88b710115fd1a2bf79454c888a98d914c6f2298d03655946caab8d940e1b2800362c366c57c4cf1bd19e342308d9c611a58ba97a1752bc26ed144dd9b89b24493645f26c3b64d86c49a190134312178f4c2f1e285dfce0bbf801760922ec07c5c36b0b86c80826cc104d2820705040dee0802ca1004ec1fcad83f93107aa880f54d81e94b03d288 ++
      wordBlock 23 40 0xa72c9d4e58ca9bf78d37ec79baa773754465e806cbcfe38f65a71ecade3c3674786c08d87611b0e52346cc468d8a8c7b6918f661febf53fd7dc7e23e8fc4799f7eb7befd457ceee6f9dd25f2c5c3e58aa645046c89fe591163b2229d63f804c7efd1817b8302f625d4b0cba95e167b0c2cf60a
theorem h424_0 : d424.checked b424_0=true := by decide +kernel

def b424_1 : List Nat := wordBlock 24 60 0x86af7f86af3983d3f183d3ab839bab839b657f81117f80e77f67eb7f67a57f5a857f5a3f7f534e7f52fa7f48967f48427932cf7932c177d78977d75f77a71877a6c477a1bc77a16875f97775f9697411c37411b57275ea7275c07025f77025cd70234970231f7004c77004816d421c6d41f26c4e426c4e186871b768718d68487d684837683e98683e4461b20661b1f8612c0a612bfc5b45325b45165a393a5a391e560a1b5609f1559b7c559b60556d8a556d52 ++
      wordBlock 24 40 0xa34f3fa34ef99c99919c994b9c95089c94b49bbedd9bbeb39b89109b88bc9b38e19b38b79b1a5f9b1a19969dd1969da79695c796959d9671e99671a3966f3b966ef5965d4c965cf88ee9918ee9678ee4358ee40b8ebda98ebd638ebbce8ebb7a8eabba8eab6687197d871937870ec5870e7f870a3c8709e8
theorem h424_1 : d424.checked b424_1=true := by decide +kernel

def b424_2 : List Nat := wordBlock 24 28 0xc7173ec716eac5980cc597b8c184d3c1848dbe73adbe7367ba592fba5921ba44a0ba444cb9d166b9d112b2cb89b2cb5fb0405fb04035ac289dac2873aa96a9aa967faa68d8aa68aea47487a47441a44875a4482f
theorem h424_2 : d424.checked b424_2=true := by decide +kernel

def bad424 : List Nat := (b424_0 ++ (b424_1 ++ b424_2))
theorem ok424 : d424.checked bad424=true :=
  (PointBits.Chart.checked_append _ h424_0 (PointBits.Chart.checked_append _ h424_1 h424_2))

end Seven.GateBits.Sparsebeta1betaPlan27
