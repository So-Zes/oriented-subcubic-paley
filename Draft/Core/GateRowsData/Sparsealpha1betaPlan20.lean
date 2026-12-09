module

public import Draft.Core.GatePointBits
public import Draft.Core.GateChunkBits

@[expose] public section

/-! # Single-request tests for the signed exterior colours -/

namespace Seven.GateBits.Sparsealpha1betaPlan20

open GateTable PointBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def codes1109 : Array Nat := (wordBlock 8 60 0xc10dc10dc10dc10dc10dc10dc10dc10dc100c100c100c100c100c100c100c100 ++
      wordBlock 8 4 0x0).toArray
def d1109 : Chart :=
  let commands : Array Action := #[.empty, .directed .zero (.low 4), .directed (.low 4) .zero]
  ⟨[.tip,.run,.run,.mark,.mark,.mark],[2,49,49,14,14,14],(wordBlock 2 60 0x6666666644444444 ++
      wordBlock 2 4 0x0).toArray.map (fun i => commands[i]!)⟩

def b1109_0 : List Nat := wordBlock 22 60 0x6e9169ba3966e8b49b8a526cfd29af4426bc1b9ae98a6b96d9994d6662b899478264ff693290a4c70193114e43d6290e01a396498e4a9a38a9c8d2c423387f8bf7c62f9598bdaae2eacd8b16ae26070c9803b25fddc97eb325f4ac97ba325eb7c9789325dc2c77aab1d2ccc72fa31c566c69bdf139a684c5ae1313a84c426130a784c05212f8184bc7e12eee8299020a361828b3a0a29d8289b20a1d98286a20a177828392 ++
      wordBlock 22 40 0x9cce3a725c69c787a64c5698c93a61cde93082a4b8da90b2fa422ca867eaa174ca72d9c9cb5ae72ca79cb1da72aee9caaf6729f99ca7227274b9c9276722e49c8ace721ef9c86fa71f419c762271d579c724e71c629c6b6a708189bd55a6f4309bacc66eb009baa7a6ea0b9ba5e2
theorem h1109_0 : d1109.checked b1109_0=true := by decide +kernel

def b1109_1 : List Nat := wordBlock 23 60 0x812b07023d8e04629c08acb810f770212ae040cdc0801380fa0701672e00761bfe3e37fbe96ff0eedfdf91bbfa7377bc3eef3e4dbd70b36dd126d9b84d8dec9a6045342a7a684294b5aff947eb328f43651e55ca3c7a94783128ee1651d794a3a909474bf28e8ba516adca2c9794586b28aab651525ca29e994530f289ffe513ceca273b944db328954651277ca22a3943feb287cc650f67ca1d479439cb28675650389c9f45193c31f273b36 ++
      wordBlock 23 40 0xb503b566892accd5158c132ac1a57537afea49dbd02b2f9c3bef32a77e62f6bcc54e38ed7771d904e32091c637f385e7c70ba4ae0c2f5c13ae38266770498de092b9c123eb82433f047d4e08ee5c11d0782388703bf6e0627dc0c1eb8180c702f54e05ad5c0aaf38149a702870e0501dc09d2b
theorem h1109_1 : d1109.checked b1109_1=true := by decide +kernel

def b1109_2 : List Nat := wordBlock 24 60 0x94b76d9497459494359492ad948f9d948c8d94897d9487f59484e5947d3d947285946c659469559467cd9464bd945d159456f59453e594525d944f4d94215d93d65593325592398192063591f93191bf018fe22d8fc2058fa5b18f8b818ed1758da5558c77ad8ab705898ae589833d84845f8442cd82773682772781946981909580dd2a7cc2ba7bb7327a2f8679d52e793f1e77c7f67731e6772e1274178f7412f773825273822560a9825dbcba5d4aa65cdba2 ++
      wordBlock 24 40 0xa5fff9a3f2c1a268ada07171a02669a021d19e96629e94169e4e5b9e4e3d9b8b319b88e59b88219b875d9b86999b85119b844d9b83899b64259b334d9b31019a08b59a04e196c0d196b61995b8ad95b4159598859593ed954d7d95027594facd94ee8d94edc994ed0594eb7d94e93194e6e594e55d94e499
theorem h1109_2 : d1109.checked b1109_2=true := by decide +kernel

def b1109_3 : List Nat := wordBlock 24 60 0xba841eba835aba81d2ba804aba7f86ba7ec2b97809b97435b8e2bdb8de25b83d5db81d35b67e5ab5e84ab5d9beb5b996b4c0c2b037f5afecedafa1e5af8c75af8a29af56ddaf5491af0bd5af0801af042daf01e1af011daf0059aefe0daefd49aefc85aefa39aef665aef4ddaef419aef291aee961aedea9aed63daed4b5aed3f1aed269aec939aec0cdaebf45aebe81aebcf9aeb615aeb48daeb3c9aeb241ae75c5ac9121ac7bb1ac6021a9d4bda8a651a85b49 ++
      wordBlock 24 40 0xc419f2c416e2c4161ec3fa8ec3af86c3647ec35fe6c33caec33beac33b26c3399ec33816c33752c33506c3337ec31976c1d669c1cf85c1cec1c1cdfdc1cc75c1cbb1c1caedc1ca29c1c7ddc16f02c16a6ac121aec11f62bfc9f5bf9a7dbf7eedbf64e5beeb29baf632baeb7ababd8aba9742ba87f2ba866a
theorem h1109_3 : d1109.checked b1109_3=true := by decide +kernel

def b1109_4 : List Nat := wordBlock 24 23 0xc8f3cac8de5ac4dba6c4909ec48ccac485e6c48212c45732c4504ec44f8ac44c7ac44bb6c44596c444d2c441c2c440fec43adec43a1ac4370ac43646c42c52c4219ac41ab6
theorem h1109_4 : d1109.checked b1109_4=true := by decide +kernel

def bad1109 : List Nat := ((b1109_0 ++ b1109_1) ++ (b1109_2 ++ (b1109_3 ++ b1109_4)))
theorem ok1109 : d1109.checked bad1109=true :=
  (PointBits.Chart.checked_append _ (PointBits.Chart.checked_append _ h1109_0 h1109_1) (PointBits.Chart.checked_append _ h1109_2 (PointBits.Chart.checked_append _ h1109_3 h1109_4)))

end Seven.GateBits.Sparsealpha1betaPlan20
