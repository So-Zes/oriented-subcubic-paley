module

public import Draft.Core.GateClassBank
public import Draft.Core.GateClassMasks

@[expose] public section

/-! # Certifying an exceptional sign by intersecting the masks of all possible port names -/

namespace Seven.GateTable.ClassPlan

open Finset NamedQuery ClassMasks

variable {P : Stencil} {positive : 0 < (portList P.kinds).length}

private theorem only_names {bans : List PortPair} (dist : separated P positive bans=true)
    {cls : Slot P.kinds → Slot P.kinds} (lower : ∀ i, cls i ≤ i) (fixed : ∀ i, cls (cls i)=cls i)
    (apart : ∀ a b : Slot P.kinds, WithinTwo (skeleton P.edges.toFinset P.state)
      (a.port.neighbour P) (b.port.neighbour P) → cls a≠cls b) :
    ∃ ids ∈ GateBits.partitions (fun _ => 0) bans (portList P.kinds).length, decodeClass positive ids=cls := by
  let n := (portList P.kinds).length
  let f (j : ℕ) := (cls (slot positive j)).val
  have before (i : ℕ) (hi : i < n) : f i ≤ i := by
    have bound := lower (slot positive i)
    change f i ≤ i%n at bound
    rwa [Nat.mod_eq_of_lt hi] at bound
  have same (i : ℕ) (_ : i < n) : f (f i)=f i := by simp only [f,slot_val,fixed]
  have different (e : PortPair) (he : e ∈ bans) (_ : e.1 < n) (_ : e.2 < n) : f e.1≠f e.2 := by
    have near := SinglePlan.close_sound (List.all_eq_true.1 dist e he)
    exact fun eq => apart _ _ near (Fin.ext eq)
  let ids := GateBits.classPrefix f n
  refine ⟨ids,GateBits.partition_present before same (fun _ _ => rfl) different,?_⟩
  funext i
  have hit : ids.getD i.val 0=f i.val := by simp [ids,GateBits.classPrefix,List.getD_eq_getElem?_getD,i.isLt,n]
  simp only [decodeClass,hit,f,slot_val]

/-- Every name pattern first checks whether any exceptional index has the required equalities. -/
def masked (P : Stencil) (positive : 0 < (portList P.kinds).length) (bits : ℕ) (small : List ℕ) (s : ℕ)
    (bans : List PortPair) (rows : List (ℕ × ClassPlan)) : Bool :=
  let v := columns P.kinds small
  let top := small.length
  (GateBits.partitions (fun _ => 0) bans (portList P.kinds).length).all fun ids =>
    let cls := decodeClass positive ids
    let live := ClassMasks.compatible v top cls
    if live=0 then true else
      match rows.lookup (GateBits.number bits ids) with
      | none => false
      | some p => check P positive [] s cls p &&
        decide (live &&& allowed v top (p.direct positive)=0) &&
        (if p.kind=2 then decide (live &&& allowed v top (p.back positive)=0) else true)

private theorem add_colours {small : List ℕ} {s : ℕ} {cls : Slot P.kinds → Slot P.kinds} {p : ClassPlan}
    (geometry : check P positive [] s cls p=true)
    (front : clears P.kinds small s cls (p.direct positive)=true)
    (backward : p.kind=2 → clears P.kinds small s cls (p.back positive)=true) : check P positive small s cls p=true := by
  have combine (q : Query (Slot P.kinds)) (old : admissible P [] s cls q=true)
      (colours : clears P.kinds small s cls q=true) : admissible P small s cls q=true :=
    Bool.and_eq_true_iff.2 ⟨(Bool.and_eq_true_iff.1 old).1,colours⟩
  obtain ⟨one,more⟩ := Bool.and_eq_true_iff.1 geometry
  apply Bool.and_eq_true_iff.2
  refine ⟨combine _ one front,?_⟩
  by_cases both : p.kind=2
  · rw [ite_eq_left both] at more ⊢
    exact combine _ more (backward both)
  · simpa only [ite_eq_right both] using more

/-- Read the chosen request at the actual name pattern of the exceptional colouring. -/
theorem bank_masked {bits s t : ℕ} {small bad : List ℕ} {bans : List PortPair} {rows : List (ℕ × ClassPlan)}
    (dist : separated P positive bans=true)
    (active : ∀ w ∈ bad, signatureFits P.kinds s w=true → w ∈ small ∧ signatureFits P.kinds t w=true)
    (table : masked P positive bits small t bans rows=true) : ByClass P bad s := by
  intro cls lower fixed apart live
  obtain ⟨w,hw,fit,compat⟩ := live
  obtain ⟨ids,hids,real⟩ := only_names dist lower fixed apart
  let v := columns P.kinds small
  let present := ClassMasks.compatible v small.length cls
  have used : present≠0 := by
    obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.1 (active w hw fit).1
    have bit := compatible_at (⟨j,hj⟩ : Fin small.length) compat
    change present.testBit j=true at bit
    intro empty
    simp [empty] at bit
  have chosen := List.all_eq_true.1 table ids hids
  change (if ClassMasks.compatible v small.length (decodeClass positive ids)=0 then true else
      match rows.lookup (GateBits.number bits ids) with
      | none => false
      | some p => check P positive [] t (decodeClass positive ids) p &&
        decide (ClassMasks.compatible v small.length (decodeClass positive ids) &&& allowed v small.length (p.direct positive)=0) &&
        (if p.kind=2 then decide (ClassMasks.compatible v small.length (decodeClass positive ids) &&&
          allowed v small.length (p.back positive)=0) else true))=true at chosen
  rw [real,ite_eq_right used] at chosen
  cases hp : rows.lookup (GateBits.number bits ids) with
  | none => simp [hp] at chosen
  | some p =>
    simp only [hp,Bool.and_eq_true_iff,decide_eq_true_eq] at chosen
    apply strategy active (p:=p) (positive:=positive)
    apply add_colours chosen.1.1 (clears_of_mask chosen.1.2)
    intro both
    apply clears_of_mask
    simpa only [ite_eq_left both,decide_eq_true_eq] using chosen.2

end Seven.GateTable.ClassPlan
