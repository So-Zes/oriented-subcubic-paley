module

public import Draft.Core.GateClassMaskBank
public import Draft.Core.GateChunkBits

@[expose] public section

/-! # Signed named exceptions of the beta1beta gate -/

namespace Seven.GateCore.beta1betaClass606S34

open GateTable

def small : List ℕ := GateBits.wordBlock 25 60 0x7844033c20b19e10546f067947833bc3c18a39e084d0f0424c7819273c0c7d5e063dcf0123a78090bbbaec95dd763cee2f677717acbb2cb61d8c5f4ec62d77611493b088bdd84442ec17f2760be7ba9eb65d4f5a4ea6328753182ba95709d4ab3eea555c752aa03a86b01d43548ea1a67750a7bba853a5d414a8ea0a3874fa723a7d321d3d458e9ea107462f53a31771d014ace80a4873444db9a2251ccdc4ee66e20733060b9982e9cc9170e64895732057399022dcc00a0e60034 ++
      GateBits.wordBlock 25 60 0x85cc9ac2e64821622290b106f85883442c197a160c850b03a98581d142b78ea15bc2f0ac60785630042b0d661586a50996b584cb504263aca131d4909698484a76fc253b6212875b090337848198423da1a11ecc708f5f6846838423418a116b3b08b58883b0bf41d858a0de1e506f0d682808441403ea09bd6d04de9a81b786c0dbbe206d8bf036c4a817cdf40be66e05b71f02db8881586940ac31205519102a8ba7927d03c93e11e493aef249c9787c623c28b65e145a4f0880d ++
      GateBits.wordBlock 25 60 0x95cc97cae64a253994d29cc8a942c164a160424fc90b27e47791e50ac8f281e4379bb21bccf90157bc80abc240104320081a9002b9c8015b240058b2002be90000f480000a3ff5771ffab48ff023c7f81023fbfdf1fdfe88fe970c7f4b6a3f659d1fb2ab8fd93447ec9323f5f4b1faf978fc67247e33223ee4e11f72548fb908c7dc82a3edec71f6f5c87d9d2c3ece421e9c9b0f20ce87905943c80f61e3b2b0f1d80868ed3c3476821a272d0d137a85d09fc2e84aa1733730b99b2 ++
      GateBits.wordBlock 25 60 0xa46d54522edb6911fd1488fcca43921521c8d290df7f484787a423c051c6cca8de66b46f32ea3697d51b4b168da57d46cdb1a366d5513439689a1bd44ab61a255ad50aecf685765f42b855a15c27503c46281e1f940ab1da0558b4fb39a67d9cc53ebe559f5f274faf8c27d7c453ea0cd9f505fcfa82e67d3bcb3e9dde9f4c564fa627a7c9b3b3e4d889f05534f82a627c0a953e053c9e7096cf384627982633cc12a9e59e5cf2cf1279272b3c93879e28564f142427881313c407c ++
      GateBits.wordBlock 25 60 0xbadd945d6ec16eb2b49759581baca895d65412eb1a11758cfab2970bd94b826c352fb61a976af7314d7b9852bb1e1b5d8f06ae9e1ad74f09eb703ab5b81ceaccfccd667e12b339e5599ce4accd1ed6668a2b32f1f59977aacca70d665332b2e93b597496acb66dd65b352b2d96d596ca8acaa48d6551f2b2994b594c97aca643d6531cab25e1b592ef8ac84de5642682b21313590974ac7cd4563e632b1ad4d58d698a482e852416d2920637490314a47172d238b5e91b5db48dabd ++
      GateBits.wordBlock 25 36 0xbfd91c5fec856fd06b97e8340be153adf0a9baf4d1d97a68d0bc2dda5e16e62f075cb783adebb29e8dd94f2aeca69b765338bb273e5d93982ec5769762b91bb0464dd8230aebd14375e89abaf3045d79796ebc15975e089baeeff5d7776eebb6a175db2dbae0425d70186eb7f9f75bfc8

def bans : List PortPair := [(1,2),(1,3),(1,4),(2,4),(3,4),(0,5),(2,5),(0,6),(3,6),(4,6),(0,7),(5,7),(6,7)]

def plans : List (ℕ × ClassPlan) := [
  (1899245584,⟨1,(3,0),[],[]⟩),
  (372518928,⟨1,(1,0),[],[]⟩),
  (1983131664,⟨1,(3,0),[],[]⟩),
  (1984180240,⟨1,(4,0),[],[]⟩),
  (827600912,⟨1,(3,0),[],[]⟩),
  (1096036368,⟨1,(4,0),[],[]⟩),
  (1901342736,⟨1,(5,0),[],[]⟩),
  (357838864,⟨0,(0,0),[(1,3)],[]⟩),
  (894709776,⟨1,(3,0),[],[]⟩),
  (1968451600,⟨1,(5,0),[],[]⟩),
  (374616080,⟨1,(1,0),[],[]⟩),
  (911486992,⟨1,(3,0),[],[]⟩),
  (1179922448,⟨1,(4,0),[],[]⟩),
  (1985228816,⟨1,(5,0),[],[]⟩),
  (1900282384,⟨0,(0,0),[(2,4)],[]⟩),
  (1984168464,⟨0,(0,0),[(2,4)],[]⟩),
  (1901330960,⟨1,(5,0),[],[]⟩),
  (374604304,⟨1,(1,0),[],[]⟩),
  (1985217040,⟨1,(5,0),[],[]⟩),
  (1901077008,⟨0,(0,0),[(1,7)],[]⟩),
  (374350352,⟨1,(1,0),[],[]⟩),
  (1984963088,⟨0,(0,0),[(1,7)],[]⟩),
  (1981030928,⟨0,(0,0),[(1,2)],[]⟩),
  (1901339152,⟨0,(0,0),[(0,4)],[]⟩),
  (374612496,⟨0,(0,0),[(0,4)],[]⟩),
  (1985225232,⟨1,(5,0),[],[]⟩),
  (1898983952,⟨0,(0,0),[(0,2)],[]⟩),
  (372257296,⟨1,(1,0),[],[]⟩),
  (1982870032,⟨1,(3,0),[],[]⟩),
  (827339280,⟨0,(0,0),[(1,3)],[]⟩),
  (1901081104,⟨1,(5,0),[],[]⟩),
  (374354448,⟨1,(1,0),[],[]⟩),
  (911225360,⟨1,(3,0),[],[]⟩),
  (1984967184,⟨1,(5,0),[],[]⟩),
  (1981035024,⟨0,(0,0),[(1,2)],[]⟩),
  (1899246096,⟨1,(3,0),[],[]⟩),
  (1916023312,⟨1,(3,0),[],[]⟩),
  (372519440,⟨1,(1,0),[],[]⟩),
  (1983132176,⟨1,(3,0),[],[]⟩),
  (1900294672,⟨1,(4,0),[],[]⟩),
  (373568016,⟨1,(1,0),[],[]⟩),
  (1984180752,⟨1,(4,0),[],[]⟩),
  (827601424,⟨1,(3,0),[],[]⟩),
  (1096036880,⟨0,(0,0),[(0,2)],[]⟩),
  (1901343248,⟨1,(5,0),[],[]⟩),
  (307507728,⟨0,(0,0),[(0,2)],[]⟩),
  (844378640,⟨0,(0,0),[(0,2)],[]⟩),
  (1112814096,⟨0,(0,0),[(1,3)],[]⟩),
  (1918120464,⟨1,(5,0),[],[]⟩),
  (357839376,⟨0,(0,0),[(1,3)],[]⟩),
  (626274832,⟨0,(0,0),[(1,3)],[]⟩),
  (894710288,⟨1,(3,0),[],[]⟩),
  (1163145744,⟨1,(4,0),[],[]⟩),
  (1968452112,⟨1,(5,0),[],[]⟩),
  (374616592,⟨1,(1,0),[],[]⟩),
  (643052048,⟨0,(0,0),[(1,3)],[]⟩),
  (911487504,⟨1,(3,0),[],[]⟩),
  (1179922960,⟨1,(4,0),[],[]⟩),
  (1985229328,⟨1,(5,0),[(6,7)],[]⟩)]

private theorem positive : 0 < (portList (packedStencil 3 606).kinds).length := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem separated : ClassPlan.separated (packedStencil 3 606) positive bans=true := by decide +kernel

theorem signatures : small.all (signatureFits (packedStencil 3 606).kinds 34)=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem computed : ClassPlan.masked (packedStencil 3 606) positive 4 small 34 bans plans=true := by decide +kernel

theorem extension (bad : List ℕ) (directions : ℕ)
    (incl : ∀ w ∈ bad, signatureFits (packedStencil 3 606).kinds directions w=true → w ∈ small) :
    ByClass (packedStencil 3 606) bad directions := by
  apply ClassPlan.bank_masked separated _ computed
  intro w hw sig
  have found := incl w hw sig
  exact ⟨found,List.all_eq_true.1 signatures w found⟩

end Seven.GateCore.beta1betaClass606S34
