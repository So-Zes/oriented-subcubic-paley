module

public import Draft.Core.GateClassMaskBank
public import Draft.Core.GateChunkBits

@[expose] public section

/-! # Signed named exceptions of the alpha1beta gate -/

namespace Seven.GateCore.alpha1betaClass607S36

open GateTable

def small : List ℕ := GateBits.wordBlock 24 51 0xc7eb04c7e5ccc7e5bec7e5bdc7e5a8c7e572c5b285c58d01c1bdcaab0652a90437a8f996a8f97fa8f97aa8f978a8f91aa49497a4498f8c1fdb8c1faa8a12768a127271ba887124786f3c316b25396b228b6b22816b227d6b227a6b21c1546de5546d214c38434c3841316f43316ee12d54722d54711ab8961ab33a18abdc18a3d2169e261698ca148be6148938127eae127c001076fc106ef2

def bans : List PortPair := [(0,2),(1,2),(1,3),(0,4),(2,4),(3,4),(1,5),(2,5),(3,5),(4,5),(0,6),(0,7),(1,7),(3,7),(6,7)]

def plans : List (ℕ × ClassPlan) := [
  (1918120448,⟨0,(0,0),[(0,3)],[]⟩),
  (1951674880,⟨0,(0,0),[(0,3)],[]⟩),
  (1985229312,⟨0,(0,0),[(0,3)],[]⟩),
  (1918108176,⟨0,(0,0),[(0,1)],[]⟩),
  (1951662608,⟨0,(0,0),[(0,1)],[]⟩),
  (1985217040,⟨0,(0,0),[(0,1)],[]⟩),
  (1979982352,⟨0,(0,0),[(1,2)],[]⟩),
  (1901339152,⟨0,(0,0),[(0,4)],[]⟩),
  (1918116368,⟨0,(0,0),[(0,4)],[]⟩),
  (1179918864,⟨0,(0,0),[(0,4)],[]⟩),
  (1448354320,⟨0,(0,0),[(1,2)],[]⟩),
  (1985225232,⟨0,(0,0),[(0,4),(1,2)],[]⟩),
  (637809168,⟨0,(0,0),[(1,2)],[]⟩),
  (1979986448,⟨0,(0,0),[(1,3)],[]⟩),
  (559165968,⟨0,(0,0),[(0,4)],[]⟩),
  (1901343248,⟨0,(0,0),[(0,4)],[]⟩),
  (1918120464,⟨0,(0,0),[(1,3)],[]⟩),
  (592720400,⟨0,(0,0),[(0,4)],[]⟩),
  (1934897680,⟨0,(0,0),[(0,4)],[]⟩),
  (1951674896,⟨0,(0,0),[(0,1)],[]⟩),
  (1968452112,⟨0,(0,0),[(0,7)],[]⟩),
  (643052048,⟨0,(0,0),[(1,2)],[]⟩),
  (1179922960,⟨0,(0,0),[(0,4)],[]⟩),
  (1448358416,⟨0,(0,0),[(1,3)],[]⟩),
  (1985229328,⟨0,(0,0),[(0,4),(1,3)],[]⟩)]

private theorem positive : 0 < (portList (packedStencil 1 607).kinds).length := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem separated : ClassPlan.separated (packedStencil 1 607) positive bans=true := by decide +kernel

theorem signatures : small.all (signatureFits (packedStencil 1 607).kinds 36)=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem computed : ClassPlan.masked (packedStencil 1 607) positive 4 small 36 bans plans=true := by decide +kernel

theorem extension (bad : List ℕ) (directions : ℕ)
    (incl : ∀ w ∈ bad, signatureFits (packedStencil 1 607).kinds directions w=true → w ∈ small) :
    ByClass (packedStencil 1 607) bad directions := by
  apply ClassPlan.bank_masked separated _ computed
  intro w hw sig
  have found := incl w hw sig
  exact ⟨found,List.all_eq_true.1 signatures w found⟩

end Seven.GateCore.alpha1betaClass607S36
