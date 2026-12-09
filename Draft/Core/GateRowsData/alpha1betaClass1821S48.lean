module

public import Draft.Core.GateClassMaskBank
public import Draft.Core.GateChunkBits

@[expose] public section

/-! # Signed named exceptions of the alpha1beta gate -/

namespace Seven.GateCore.alpha1betaClass1821S48

open GateTable

def small : List ℕ := GateBits.wordBlock 24 60 0x42066040952f4095283ffc9e3ffc713ffc6a3e8f843e8f763c14f23c14d629934229933b2993342993262783042782e82740ac274006273fea25c61b25c60d23dc1f23dc1823b3a323b39c23b39523b38e23b38723b38023b379232b58232b43232b3c232b35232af2232ad621d65121d64a215bb4215b98210e0c210dfc210df7210df0210def210dee210ded210dec210deb210dea210de9210de81f5bdb1f5bd4092fa7092fa004a2a404a28802e81102e803 ++
      GateBits.wordBlock 24 60 0x616d6460f51d60f5165f38495f38425f383b5f382d5eeb4d5eea935eea8c5ebf8e5ebf805c9d635c9d5c5b488d5b48785acdd45acdcd5acdc65acdb859134159133358ce0258cdfb58cdf458cde6469c32469c24464c60464c59464c52464c4b464c44464c3d464c36462ed1462eca462e54462e4d462e46462e3844b47e44b47044b45b44b45442a1c742a1c0427f2b427f1d42068142067e42067742067042066e420666420665420664420663420662420661 ++
      GateBits.wordBlock 24 60 0x948a5c93f23793f23092857692856192855a92855392403092400d800e52800e447fe3c57fe3727fe3647e269e7e26977e26907e26897e26827e267b7e26747dd9147dd90d7dd9067dd8f87dd8e87dd8da7dae347dae187bf1607bf14479decc79deb779deb079dea978018178017a75cc5175cc43759c2a759c29759c25759c24759c23759c22759c21759c20759c1f759c1c759c0e759c0a7587127586f663056263055b630554630546616d8e616d80616d6b ++
      GateBits.wordBlock 24 57 0xb91294b91286b798beb798b0b7989bb79894b5862ab5861cb58607b58600b56379b56372b37984b37961b350ecb350d7b350d0b350c9b173c4b173b6b173a1b1739ab0f904b0f8e8af64a2af6470af644daf0e4aaf0e2eaef940aef932aef91daef9169cc75b9cc7469c77829c777b9c77749c77669a92249a920898ccf798ccf098aa7098aa5b98aa5498aa4d9697dc9697c79697c09697b994baad94ba9894ba9194ba8a948ad5948a71

def bans : List PortPair := [(1,3),(2,3),(1,4),(2,4),(3,4),(0,5),(2,5),(0,6),(1,6),(3,6),(0,7),(5,7),(6,7)]

def plans : List (ℕ × ClassPlan) := [
  (1163145728,⟨1,(4,0),[],[]⟩),
  (1968452096,⟨0,(0,0),[(4,7)],[]⟩),
  (1179922944,⟨1,(4,0),[],[]⟩),
  (1985229312,⟨0,(0,0),[(4,7)],[]⟩),
  (374616336,⟨1,(1,0),[],[]⟩),
  (911487248,⟨1,(3,0),[],[]⟩),
  (1985229072,⟨1,(5,0),[],[]⟩),
  (307245584,⟨0,(0,0),[(1,3)],[]⟩),
  (844116496,⟨1,(3,0),[],[]⟩),
  (1917858320,⟨1,(5,0),[],[]⟩),
  (374354448,⟨0,(0,0),[(1,3)],[]⟩),
  (642789904,⟨0,(0,0),[(1,3)],[]⟩),
  (911225360,⟨1,(3,0),[],[]⟩),
  (1984967184,⟨1,(5,0),[],[]⟩),
  (638857744,⟨1,(1,0),[],[]⟩),
  (1981035024,⟨0,(0,0),[(2,7)],[]⟩),
  (1917071888,⟨0,(0,0),[(1,3)],[]⟩),
  (642003472,⟨0,(0,0),[(1,3)],[]⟩),
  (1984180752,⟨0,(0,0),[(1,3)],[]⟩),
  (307507728,⟨1,(1,0),[],[]⟩),
  (844378640,⟨1,(3,0),[],[]⟩),
  (1112814096,⟨0,(0,0),[(1,3)],[]⟩),
  (1918120464,⟨1,(5,0),[],[]⟩),
  (341062160,⟨1,(1,0),[],[]⟩),
  (609497616,⟨1,(2,0),[],[]⟩),
  (877933072,⟨0,(0,0),[(1,3)],[]⟩),
  (1951674896,⟨1,(5,0),[],[]⟩),
  (357839376,⟨1,(1,0),[],[]⟩),
  (626274832,⟨1,(2,0),[],[]⟩),
  (1163145744,⟨1,(4,0),[],[]⟩),
  (1968452112,⟨1,(5,0),[],[]⟩),
  (374616592,⟨1,(1,0),[],[]⟩),
  (643052048,⟨1,(2,0),[],[]⟩),
  (911487504,⟨1,(3,0),[],[]⟩),
  (1179922960,⟨1,(4,0),[],[]⟩),
  (1985229328,⟨1,(5,0),[(1,3)],[]⟩)]

private theorem positive : 0 < (portList (packedStencil 1 1821).kinds).length := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem separated : ClassPlan.separated (packedStencil 1 1821) positive bans=true := by decide +kernel

theorem signatures : small.all (signatureFits (packedStencil 1 1821).kinds 48)=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem computed : ClassPlan.masked (packedStencil 1 1821) positive 4 small 48 bans plans=true := by decide +kernel

theorem extension (bad : List ℕ) (directions : ℕ)
    (incl : ∀ w ∈ bad, signatureFits (packedStencil 1 1821).kinds directions w=true → w ∈ small) :
    ByClass (packedStencil 1 1821) bad directions := by
  apply ClassPlan.bank_masked separated _ computed
  intro w hw sig
  have found := incl w hw sig
  exact ⟨found,List.all_eq_true.1 signatures w found⟩

end Seven.GateCore.alpha1betaClass1821S48
