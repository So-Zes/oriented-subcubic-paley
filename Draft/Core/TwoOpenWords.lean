module

public import Draft.Core.PairRowRules
public import Draft.Core.OneOpenTransfer

@[expose] public section

/-! # Nine actual colour sets for two unclosed path arms -/

variable {scalarRows : Seven.OneOpen.State → ℕ}

namespace Seven.TwoOpen

open Finset CleanWindow PathWord

abbrev Front := Pair → Colours

def Covered [OneOpen.Tables scalarRows] [TwoOpen.Tables scalarRows] (g : Family) (t p : Bool) (U : Front) : Prop := ∃ i : Index g,
  side (Tables.code i)=t ∧ (previous (Tables.code i)=true → p=true) ∧ ∀ j x, bit (rowAt (Tables.code i) j) x=true → x ∈ U j

def start (c : PathWord.Colour) (t : Bool) : Front :=
  fun j => spread t (row true (OneOpen.arm (first j)) ∩ row true (c+OneOpen.arm (second j)))

def advance (t : Bool) (l : OneOpen.Letter) (U : Front) : Front :=
  fun j => spread (!t) (U j ∩ view (OneOpen.palette t l))

def scan (t : Bool) (U : Front) : List OneOpen.Letter → Bool × Front
  | [] => (t,U)
  | l::ls => scan (!t) (advance t l U) ls

theorem start_covered [OneOpen.Tables scalarRows] [TwoOpen.Tables scalarRows] {g : Family} (b : isE g=false) (t : Bool) : Covered g t false (start (origin g) t) := by
  obtain ⟨i,checked⟩ := Tables.b_seed b t
  obtain ⟨sg,previousFlag,all⟩ := read checked
  refine ⟨i,sg,previousFlag,?_⟩
  intro j x bitAt
  have hit := all j x bitAt
  by_cases dead : origin g=0 ∧ first j≠second j
  · simp [bStart,dead,bit] at hit
  · simp only [bStart,ite_eq_right dead,OneOpen.bit_sweep,bit_meet,OneOpen.bit_neighbourhood] at hit
    obtain ⟨a,⟨left,right⟩,edge⟩ := hit
    exact mem_spread.2 ⟨a,mem_inter.2 ⟨mem_row.2 left,mem_row.2 right⟩,edge⟩

theorem step_covered [OneOpen.Tables scalarRows] [TwoOpen.Tables scalarRows] {g : Family} (b : isE g=false) {t p : Bool} {U : Front}
    (old : Covered g t p U) (l : OneOpen.Letter) (legal : p=false ∨ OneOpen.pinned l=false) :
    Covered g (!t) (OneOpen.pinned l) (advance t l U) := by
  obtain ⟨i,sg,prev,rows⟩ := old
  have permitted : previous (Tables.code i)=false ∨ OneOpen.pinned l=false := by
    rcases legal with no | mark
    · exact Or.inl (Bool.eq_false_iff.2 (fun h => Bool.false_ne_true (no.symm.trans (prev h))))
    · exact Or.inr mark
  obtain ⟨k,valid⟩ := Tables.b_step b i l permitted
  obtain ⟨typ,free,subset⟩ := read valid
  refine ⟨k,typ.trans (congrArg Bool.not sg),free,?_⟩
  intro j x member
  have h := subset j x member
  simp only [stepRows,b,Bool.false_eq_true,ite_false,sg,OneOpen.bit_sweep,bit_meet] at h
  obtain ⟨v,⟨front,mask⟩,edge⟩ := h
  exact mem_spread.2 ⟨v,mem_inter.2 ⟨rows j v front,mem_view.2 mask⟩,edge⟩

theorem scan_covered [OneOpen.Tables scalarRows] [TwoOpen.Tables scalarRows] {g : Family} (b : isE g=false) {t p : Bool} {U : Front} (old : Covered g t p U)
    (ls : List OneOpen.Letter) (legal : OneOpen.Legal p ls) :
    ∃ flag, Covered g (scan t U ls).1 flag (scan t U ls).2 := by
  induction ls generalizing t p U with
  | nil => exact ⟨p,old⟩
  | cons l ls ih => exact ih (step_covered b old l legal.1) legal.2

theorem bit_runEnd {a r x : PathWord.Colour} : bit (runEnd a r) x=true ↔
    ∃ k, paley a k ∧ paley k r ∧ paley x k := by
  simp [runEnd,OneOpen.bit_sweep,and_assoc]

theorem read_delta : ∀ (q r : PathWord.Colour), paley r q → ∃ j, r=q+delta j := by decide +kernel

theorem split_pair : ∀ (j k : OneOpen.Slot), first (pair j k)=j ∧ second (pair j k)=k := by decide +kernel

theorem close_two [OneOpen.Tables scalarRows] [TwoOpen.Tables scalarRows] {g : Family} (b : isE g=false) {t p : Bool} {U : Front} (ok : Covered g t p U)
    {r s : PathWord.Colour} (rq : paley r 0) (sc : paley s (origin g)) :
    ∃ j x a b', x ∈ U j ∧ paley (OneOpen.arm (first j)) a ∧ paley a r ∧ paley x a ∧
      paley (origin g+OneOpen.arm (second j)) b' ∧ paley b' s ∧ paley x b' := by
  obtain ⟨i,_,_,rows⟩ := ok
  obtain ⟨k,rAt⟩ := read_delta 0 r rq
  obtain ⟨m,sAt⟩ := read_delta (origin g) s sc
  obtain ⟨z,bitAt⟩ := Tables.b_both b i (pair k m)
  rw [(split_pair k m).1,(split_pair k m).2,←sAt,show delta k=r by simpa only [zero_add] using rAt.symm] at bitAt
  obtain ⟨j,_,h⟩ := (bit_any ..).1 bitAt
  obtain ⟨v,e⟩ := bit_meet.1 h
  obtain ⟨l,h'⟩ := bit_meet.1 e
  obtain ⟨a,edgesA⟩ := bit_runEnd.1 l
  obtain ⟨b',edgesB⟩ := bit_runEnd.1 h'
  exact ⟨j,z,a,b',rows j z v,edgesA.1,edgesA.2.1,edgesA.2.2,edgesB⟩

theorem propagate {L : ℕ → Colours} {t : Bool} {xs : List (ℕ × Bool)} {ls : List OneOpen.Letter}
    (reads : OneOpen.Reads L t xs ls) (U : Front) (j : Pair) (B : Colours) (atStart : U j ⊆ B) :
    (scan t U ls).2 j ⊆ OpenWord.front L xs B := by
  induction xs generalizing t U B ls with
  | nil =>
    cases ls with
    | nil => exact atStart
    | cons => exact reads.elim
  | cons head tail ih =>
    obtain ⟨v,sg⟩ := head
    cases ls with
    | nil => exact reads.elim
    | cons l ls =>
      obtain ⟨rfl,subset,rest⟩ := reads
      apply ih rest (advance t l U) (spread (!t) (B ∩ L v))
      intro x hx
      obtain ⟨a,seen,edge⟩ := mem_spread.1 hx
      obtain ⟨left,right⟩ := mem_inter.1 seen
      exact mem_spread.2 ⟨a,mem_inter.2 ⟨atStart left,subset right⟩,edge⟩

end Seven.TwoOpen
