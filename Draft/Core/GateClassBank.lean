module

public import Draft.Core.GateClassQueries

@[expose] public section

/-! # Completeness of stored requests on all occurring port-name partitions -/

namespace Seven.GateTable

open Finset

/-- A signed row can be read with the actual representative map. -/
def ByClass (P : Stencil) (bad : List ℕ) (s : ℕ) : Prop :=
  ∀ cls : Slot P.kinds → Slot P.kinds, (∀ i, cls i ≤ i) → (∀ i, cls (cls i)=cls i) →
    (∀ a b : Slot P.kinds, WithinTwo (skeleton P.edges.toFinset P.state) (a.port.neighbour P) (b.port.neighbour P) → cls a≠cls b) →
    (∃ w ∈ bad, signatureFits P.kinds s w=true ∧ Compatible cls w) → NamedStrategy P bad s cls

theorem ByClass.single {P : Stencil} {bad : List ℕ} {s : ℕ}
    (plan : (∃ w ∈ bad, signatureFits P.kinds s w=true) → SingleRequest P bad s) : ByClass P bad s := by
  intro cls _ fixed separate live
  obtain ⟨w,hw,matchSign,_⟩ := live
  cases plan ⟨w,hw,matchSign⟩ with
  | basic row => exact .simple row
  | different a b close forbid => exact single_inequality fixed a b (separate a b close) forbid

theorem Stencil.bank_of_classes {P : Stencil} {bad : List ℕ} (cover : Covers P.kinds P.rules bad)
    (rows : ∀ s : Fin (2^P.ports.length), ByClass P bad s) : P.NamedBank := by
  classical
  let bans : Finset (Slot P.kinds × Slot P.kinds) := univ.filter fun e =>
    WithinTwo (skeleton P.edges.toFinset P.state) (e.1.port.neighbour P) (e.2.port.neighbour P)
  refine ⟨bad,bans,cover,fun _ he => (mem_filter.1 he).2,?_⟩
  intro s cls lower fixed apart
  exact rows s cls lower fixed fun a b close => apart (a,b) (mem_filter.2 ⟨mem_univ _,close⟩)

namespace ClassPlan

def classRows (P : Stencil) (positive : 0 < (portList P.kinds).length) (bits : ℕ) (small : List ℕ) (s : ℕ)
    (bans : List PortPair) (rows : List (ℕ × ClassPlan)) : Bool :=
  small.all fun w => (GateBits.partitions (fun j => reading (slot positive j) w) bans (portList P.kinds).length).all fun ids =>
    match rows.lookup (GateBits.number bits ids) with
    | none => false
    | some plan => check P positive small s (decodeClass positive ids) plan

/-- The table only enumerates name patterns compatible with an exceptional
colour tuple. The first-occurrence representation recovers the true one. -/
theorem bank {P : Stencil} {positive : 0 < (portList P.kinds).length} {bits s t : ℕ} {small bad : List ℕ}
    {bans : List PortPair} {rows : List (ℕ × ClassPlan)} (dist : separated P positive bans=true)
    (active : ∀ w ∈ bad, signatureFits P.kinds s w=true → w ∈ small ∧ signatureFits P.kinds t w=true)
    (tested : classRows P positive bits small t bans rows=true) :
    ByClass P bad s := by
  intro cls lower fixed apart live
  obtain ⟨w,hw,sig,compat⟩ := live
  let n := (portList P.kinds).length
  let f (j : ℕ) := (cls (slot positive j)).val
  let val (j : ℕ) := reading (slot positive j) w
  have smallRep (i : ℕ) (hi : i < n) : f i ≤ i := by
    have address := lower (slot positive i)
    change f i ≤ i%n at address
    rwa [Nat.mod_eq_of_lt hi] at address
  have fixedRep (i : ℕ) : f (f i)=f i := by
    simp only [f,slot_val,fixed]
  have colour (i : ℕ) : val (f i)=val i := by
    simpa only [val,f,slot_val] using (compat (slot positive i)).symm
  have separatedNames (e : PortPair) (he : e ∈ bans) : f e.1≠f e.2 := by
    have edge := SinglePlan.close_sound (List.all_eq_true.1 dist e he)
    exact fun h => apart (slot positive e.1) (slot positive e.2) edge (Fin.ext h)
  let ids := GateBits.classPrefix f n
  have seen : ids ∈ GateBits.partitions val bans n :=
    GateBits.partition_present smallRep (fun i _ => fixedRep i) (fun i _ => colour i) (fun e he _ _ => separatedNames e he)
  have chosen := List.all_eq_true.1 (List.all_eq_true.1 tested w (active w hw sig).1) ids seen
  have realNames : decodeClass positive ids=cls := by
    funext i
    have atIndex : ids.getD i.val 0=f i.val := by simp [ids,GateBits.classPrefix,List.getD_eq_getElem?_getD,i.isLt,n]
    simp only [decodeClass,atIndex,f,slot_val]
  cases hp : rows.lookup (GateBits.number bits ids) with
  | none => simp [hp] at chosen
  | some plan =>
    apply strategy active (p:=plan) (positive:=positive)
    simpa only [hp,realNames] using chosen

end ClassPlan
end Seven.GateTable
