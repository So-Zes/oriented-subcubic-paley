module

public import Draft.Core.TwoOpenWords
public import Draft.Core.FixedRows
public import Draft.Core.WordNormalization

@[expose] public section

/-! # The E family with a shared arm and an oppositely read truncated run -/

variable {scalarRows : Seven.OneOpen.State → ℕ}

namespace Seven.TwoOpen.SharedEnd

open Finset CleanWindow PathWord

def initial (r : PathWord.Colour) (U : OneOpen.Front) : Front :=
  fun p => spread true (U (first p) ∩ row false (r-OneOpen.arm (second p)))

theorem starts [OneOpen.Tables scalarRows] [TwoOpen.Tables scalarRows] {g : Family} (e : isE g=true) {U : OneOpen.Front} (live : OneOpen.Covered false false U) :
    Covered g true false (initial (origin g) U) := by
  obtain ⟨i,kind,flag,rows⟩ := live
  have clear : OneOpen.previous (OneOpen.Tables.record i)=false := Bool.eq_false_iff.2 (fun yes => Bool.false_ne_true (flag yes))
  obtain ⟨j,valid⟩ := Tables.e_seed e i kind clear
  obtain ⟨t,p,mask⟩ := read valid
  refine ⟨j,t,p,?_⟩
  intro a x h
  have useful := mask a x h
  cases allow : allowedPair g a with
  | false => simp [eStart,allow,bit] at useful
  | true =>
    simp only [eStart,allow,ite_true,OneOpen.bit_sweep,bit_meet,OneOpen.bit_neighbourhood] at useful
    obtain ⟨z,⟨prior,arc⟩,zx⟩ := useful
    exact mem_spread.2 ⟨z,mem_inter.2 ⟨rows _ _ prior,mem_row.2 arc⟩,zx⟩

theorem step [OneOpen.Tables scalarRows] [TwoOpen.Tables scalarRows] {g : Family} (e : isE g=true) {t : Bool} {U : Front} (live : Covered g t false U)
    (x : PathWord.Colour) : Covered g (!t) false (FixedRows.move t x U) := by
  obtain ⟨i,sg,_,rows⟩ := live
  obtain ⟨j,ok⟩ := Tables.e_step e i x
  obtain ⟨t',flag,cover⟩ := read ok
  refine ⟨j,t'.trans (congrArg Bool.not sg),flag,?_⟩
  intro p y hy
  have hx := cover p y hy
  have eq : (⟨x.val%7,Nat.mod_lt _ (by decide)⟩ : PathWord.Colour)=x :=
    Fin.ext (Nat.mod_eq_of_lt x.isLt)
  simp only [stepRows,e,ite_true,eq,OneOpen.bit_sweep,bit_meet,OneOpen.bit_neighbourhood,sg] at hx
  obtain ⟨z,⟨old,on⟩,zy⟩ := hx
  exact mem_spread.2 ⟨z,mem_inter.2 ⟨rows _ _ old,mem_row.2 on⟩,zy⟩

theorem read_all [OneOpen.Tables scalarRows] [TwoOpen.Tables scalarRows] {g : Family} (e : isE g=true) {t : Bool} {U : Front} (live : Covered g t false U)
    (cs : List PathWord.Colour) : Covered g (FixedRows.scan t U cs).1 false (FixedRows.scan t U cs).2 := by
  induction cs generalizing t U with
  | nil => exact live
  | cons c cs ih => exact ih (step e live c)

private theorem outgoing : ∀ q r : PathWord.Colour, paley r q → ∃ j, q=r+OneOpen.arm j := by decide +kernel

theorem close [OneOpen.Tables scalarRows] [TwoOpen.Tables scalarRows] {g : Family} (e : isE g=true) {U : Front} (live : Covered g false false U)
    {q : PathWord.Colour} (edge : paley (origin g) q) :
    ∃ p x b, x ∈ U p ∧ paley (OneOpen.arm (first p)) x ∧
      paley q b ∧ paley b (origin g-OneOpen.arm (second p)) ∧ paley b x := by
  obtain ⟨i,sg,_,rows⟩ := live
  obtain ⟨j,whereAt⟩ := outgoing q (origin g) edge
  obtain ⟨x,hit⟩ := Tables.e_last e i sg j
  rw [←whereAt] at hit
  obtain ⟨p,_,good⟩ := (bit_any ..).1 hit
  obtain ⟨old,rest⟩ := bit_meet.1 good
  obtain ⟨shared,run⟩ := bit_meet.1 rest
  simp only [OneOpen.bit_sweep,bit_meet,OneOpen.bit_neighbourhood,incident_true,incident_false] at shared run
  obtain ⟨b,⟨qb,bd⟩,bx⟩ := run
  exact ⟨p,x,b,rows _ _ old,shared,qb,bd,bx⟩

theorem origin_colour (r : PathWord.Colour) (U : OneOpen.Front) (cs : List PathWord.Colour) (p : Pair)
    {x : PathWord.Colour} (hx : x ∈ (FixedRows.scan true (initial r U) cs).2 p) :
    ∃ z ∈ U (first p), x ∈ (FixedRows.scan true (initial r (fun _ => {z})) cs).2 p := by
  let S : Front := fun j => if j=p then initial r U j else ∅
  have retain : ∀ (t : Bool) (A B : Front) (ls : List PathWord.Colour),
      A p=B p → (FixedRows.scan t A ls).2 p=(FixedRows.scan t B ls).2 p := by
    intro t A B ls
    induction ls generalizing t A B with
    | nil => exact id
    | cons c cs ih =>
      intro eq
      apply ih (!t) (FixedRows.move t c A) (FixedRows.move t c B)
      simp only [FixedRows.move,eq]
  have start : S p=initial r U p := by simp [S]
  apply FixedRows.scan_origin (U:=S) (T:=fun z => initial r (fun _ => {z})) _ true cs p x
    ((retain true S _ cs start).symm ▸ hx)
  intro j y seen
  by_cases eq : j=p
  · subst j
    obtain ⟨z,inRow,edge⟩ := mem_spread.1 (start ▸ seen)
    obtain ⟨atZ,dz⟩ := mem_inter.1 inRow
    exact ⟨z,atZ,mem_spread.2 ⟨z,mem_inter.2 ⟨mem_singleton_self _,dz⟩,edge⟩⟩
  · simp only [S,ite_eq_right eq,notMem_empty] at seen

end Seven.TwoOpen.SharedEnd

namespace Seven.PathWord.ColourChange

theorem distinct_starts (x y : Colour) : ∃ σ : Colour → Colour, Aut σ ∧ σ x=0 ∧
    ∃ g : TwoOpen.Family, TwoOpen.isE g=true ∧ σ y=TwoOpen.origin g := by
  by_cases same : x=y
  · obtain ⟨σ,auto,h⟩ := exists_aut_label x 0
    exact ⟨σ,auto,h,2,rfl,same ▸ h⟩
  rcases paley_total same with edge | edge
  · obtain ⟨σ,auto,l,r⟩ := exists_aut edge (by decide +kernel : paley 0 1)
    exact ⟨σ,auto,l,3,rfl,r⟩
  · obtain ⟨σ,auto,r,l⟩ := exists_aut edge (by decide +kernel : paley 3 0)
    exact ⟨σ,auto,l,4,rfl,r⟩

theorem shared_starts (x y : Colour) (s : Bool) : ∃ Y : ColourChange, ∃ g : TwoOpen.Family,
    TwoOpen.isE g=true ∧ Y.sign s=true ∧ Y.labels x=0 ∧ Y.labels y=TwoOpen.origin g := by
  let X := if s then ofAut id aut_id else negate
  have initial : X.sign s=true := by cases s <;> rfl
  obtain ⟨σ,auto,left,g,which,right⟩ := distinct_starts (X.labels x) (X.labels y)
  let Y := X.compose (ofAut σ auto)
  have sign : Y.sign s=X.sign s := by cases e : X.flip <;> simp only [Y,compose,ofAut,sign,e] <;> rfl
  exact ⟨Y,g,which,sign.trans initial,left,right⟩

end Seven.PathWord.ColourChange
