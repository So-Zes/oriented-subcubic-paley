module

public import Draft.Core.GateSinglePlan
public import Draft.Core.GateNameEnumeration

@[expose] public section

/-! # Signed gate requests chosen by the first occurrences of the physical names -/

namespace Seven.GateTable

open Finset NamedQuery

abbrev PortPair := ℕ × ℕ

structure ClassPlan where
  kind : ℕ
  edge : PortPair
  forward : List PortPair
  reverse : List PortPair

namespace ClassPlan

variable {P : Stencil}

def slot {ks : List Kind} (positive : 0 < (portList ks).length) (j : ℕ) : Slot ks :=
  ⟨j%(portList ks).length,Nat.mod_lt _ positive⟩

theorem slot_val {ks : List Kind} (positive : 0 < (portList ks).length) (j : Slot ks) : slot positive j.val=j :=
  Fin.ext (Nat.mod_eq_of_lt j.isLt)

def edgeSlots {ks : List Kind} (positive : 0 < (portList ks).length) (e : PortPair) : Slot ks × Slot ks :=
  (slot positive e.1,slot positive e.2)

def decodeClass {ks : List Kind} (positive : 0 < (portList ks).length) (ids : List ℕ) (j : Slot ks) : Slot ks :=
  slot positive (ids.getD j.val 0)

private instance {V : Type*} [Fintype V] [DecidableEq V] (q : Query V) : Decidable (q.Legal 4) := by
  unfold Query.Legal Matched PairTable.Apart
  infer_instance

private instance {V : Type*} [DecidableEq V] (A : Finset (V × V)) (x y : V) : Decidable (Nb A x y) := by
  unfold Nb
  infer_instance

private instance (cls : Slot P.kinds → Slot P.kinds) (q : Query (Slot P.kinds)) : Decidable (NamedNear P cls q) := by
  unfold NamedNear
  infer_instance

def admissible (P : Stencil) (small : List ℕ) (s : ℕ) (cls : Slot P.kinds → Slot P.kinds) (q : Query (Slot P.kinds)) : Bool :=
  decide (q.Legal 4) && decide (UsesReps cls q) && clears P.kinds small s cls q

private theorem strengthen {small bad : List ℕ} {s t : ℕ} {cls : Slot P.kinds → Slot P.kinds}
    {q : Query (Slot P.kinds)} (active : ∀ w ∈ bad, signatureFits P.kinds s w=true → w ∈ small ∧ signatureFits P.kinds t w=true)
    (h : admissible P small t cls q=true) : QueryRow P bad s cls q := by
  have ⟨⟨valid,reps⟩,cover⟩ := (by simpa only [admissible,Bool.and_eq_true] using h :
    ((decide (q.Legal 4)=true) ∧ (decide (UsesReps cls q)=true)) ∧ clears P.kinds small t cls q=true)
  refine ⟨of_decide_eq_true valid,of_decide_eq_true reps,List.all_eq_true.2 ?_⟩
  intro w hw
  by_cases hit : signatureFits P.kinds s w=true
  · obtain ⟨mem,matched⟩ := active w hw hit
    simpa only [hit,matched,Bool.not_true,Bool.false_or] using List.all_eq_true.1 cover w mem
  · simp [hit]

def direct {ks : List Kind} (positive : 0 < (portList ks).length) (p : ClassPlan) : Query (Slot ks) :=
  ⟨if p.kind=0 then none else some (edgeSlots positive p.edge),p.forward.map (edgeSlots positive)⟩

def back {ks : List Kind} (positive : 0 < (portList ks).length) (p : ClassPlan) : Query (Slot ks) :=
  ⟨some (edgeSlots positive p.edge).swap,p.reverse.map (edgeSlots positive)⟩

def check (P : Stencil) (positive : 0 < (portList P.kinds).length) (small : List ℕ) (s : ℕ)
    (cls : Slot P.kinds → Slot P.kinds) (p : ClassPlan) : Bool :=
  admissible P small s cls (p.direct positive) &&
    (if p.kind=2 then admissible P small s cls (p.back positive) else decide (NamedNear P cls (p.direct positive)))

theorem strategy {positive : 0 < (portList P.kinds).length} {small bad : List ℕ} {s t : ℕ}
    {cls : Slot P.kinds → Slot P.kinds} {p : ClassPlan}
    (active : ∀ w ∈ bad, signatureFits P.kinds s w=true → w ∈ small ∧ signatureFits P.kinds t w=true)
    (h : check P positive small t cls p=true) :
    NamedStrategy P bad s cls := by
  obtain ⟨one,two⟩ := Bool.and_eq_true_iff.1 h
  have forward := strengthen active one
  by_cases split : p.kind=2
  · have backward := strengthen active (show admissible P small t cls (p.back positive)=true by simpa only [ite_eq_left split] using two)
    have ne : p.kind≠0 := by omega
    exact .either _ _ _ _ (by simpa only [direct,ite_eq_right ne] using forward) backward
  · exact .short _ forward (of_decide_eq_true (by simpa only [ite_eq_right split] using two))

/-- A physical close pair cannot be assigned the same representative. -/
def separated (P : Stencil) (positive : 0 < (portList P.kinds).length) (bans : List PortPair) : Bool :=
  bans.all fun e =>
    let p := edgeSlots positive e
    SinglePlan.close (skeleton P.edges.toFinset P.state) (p.1.port.neighbour P) (p.2.port.neighbour P)

end ClassPlan
end Seven.GateTable
