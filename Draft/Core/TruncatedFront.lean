module

public import Draft.Core.TruncatedOpenTable
public import Draft.Core.OneOpenLetters
public import Draft.Core.FixedRunReading

@[expose] public section

/-! # The F table on actual fixed-letter segments of arbitrary length -/

namespace Seven.OneOpen.Truncated

open Finset CleanWindow PathWord PathWord.FixedRows

def Covered (t : Bool) (U : OneOpen.Front) : Prop := ∃ i : Index, OneOpen.side (record i)=t ∧
  ∀ j v, bit (OneOpen.rowAt (record i) j) v=true → v ∈ U j

theorem initial_covered {U : Colours} (six : 6≤U.card) (x : PathWord.Colour) : Covered true (initial U x) := by
  have omitted : ∃ z, ∀ c : PathWord.Colour, c≠z → c ∈ U := by
    by_cases all : U=univ
    · exact ⟨0,fun c _ => all.symm ▸ mem_univ c⟩
    have missing : ∃ z : PathWord.Colour, z ∉ U := by
      by_contra! h
      exact all (eq_univ_of_forall h)
    obtain ⟨z,off⟩ := missing
    have comp : Uᶜ.card≤1 := by rw [card_compl]; change 7-U.card≤1; omega
    exact ⟨z,fun c ne => by
      by_contra hc
      exact ne (card_le_one.1 comp _ (mem_compl.2 hc) _ (mem_compl.2 off))⟩
  obtain ⟨z,kept⟩ := omitted
  obtain ⟨typ,_,hits⟩ := OneOpen.read (starts z x)
  refine ⟨seed z x,typ,?_⟩
  intro j v hv
  obtain ⟨c,d,ac,notZ,dc,dx,dv⟩ := seed_hit (hits j v hv)
  refine mem_spread.2 ⟨d,mem_inter.2 ⟨?_,mem_row.2 (incident_false.2 dx)⟩,incident_true.2 dv⟩
  exact mem_spread.2 ⟨c,mem_inter.2 ⟨mem_row.2 (incident_true.2 ac),kept _ notZ⟩,incident_false.2 dc⟩

theorem move_covered {t : Bool} {U : OneOpen.Front} (live : Covered t U) (x : PathWord.Colour) :
    Covered (!t) (move t x U) := by
  obtain ⟨i,sg,old⟩ := live
  obtain ⟨t',_,rows⟩ := OneOpen.read (steps i x)
  refine ⟨next i x,t'.trans (congrArg Bool.not sg),?_⟩
  intro j v atV
  have atNext := rows j v atV
  simp only [fixedRows,OneOpen.bit_sweep,bit_meet,OneOpen.bit_neighbourhood,sg] at atNext
  obtain ⟨w,⟨atW,wx⟩,wv⟩ := atNext
  exact mem_spread.2 ⟨w,mem_inter.2 ⟨old _ _ atW,mem_row.2 wx⟩,wv⟩

theorem scan_covered {t : Bool} {U : OneOpen.Front} (live : Covered t U) (xs : List PathWord.Colour) :
    Covered (FixedRows.scan t U xs).1 (FixedRows.scan t U xs).2 := by
  induction xs generalizing t U with
  | nil => exact live
  | cons x xs ih => exact ih (move_covered live x)

theorem close {t : Bool} {U : OneOpen.Front} (live : Covered t U) {r : PathWord.Colour} (rq : paley r 0)
    (x : PathWord.Colour) : ∃ j v b, v ∈ U j ∧ paley (arm j) b ∧ paley b r ∧ paley v b ∧ paley v x := by
  obtain ⟨i,_,old⟩ := live
  obtain ⟨j,v,b,atV,arcs⟩ := terminal_hit i rq x
  exact ⟨j,v,b,old j v atV,arcs⟩

instance resolvedRows : EndRows Covered where
  start := initial_covered
  finish := fun {_ _} live cs {_} rq p => close (scan_covered live cs) rq p

end Seven.OneOpen.Truncated
