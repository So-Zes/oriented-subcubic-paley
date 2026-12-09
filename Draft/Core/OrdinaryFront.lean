module

public import Draft.Core.OneOpenLetters
public import Draft.Core.OpenFront

@[expose] public section

/-! # A common five- or six-colour front for separated ordinary letters -/

namespace Seven.OneOpen

open Finset CleanWindow PathWord

theorem ordinary_size : ∀ (t : Bool) (l : Letter), (view (palette t l)).card=if pinned l then 3 else 5 := by
  decide +kernel

def ordinary (t : Bool) (U : Colours) : List Letter → Colours
  | [] => U
  | l::ls => ordinary (!t) (spread (!t) (U ∩ view (palette t l))) ls

def lastFlag (p : Bool) : List Letter → Bool
  | [] => p
  | l::ls => lastFlag (pinned l) ls

theorem ordinary_bound (t p : Bool) (U : Colours) (ls : List Letter) (ok : Legal p ls)
    (initial : (if p then 5 else 6)≤U.card) :
    (if lastFlag p ls then 5 else 6)≤(ordinary t U ls).card := by
  induction ls generalizing t p U with
  | nil => exact initial
  | cons l ls ih =>
    apply ih (!t) (pinned l) _ ok.2
    have size := ordinary_size t l
    have room := inter_count U (view (palette t l))
    cases mark : pinned l with
    | false =>
      simp only [mark,Bool.false_eq_true,ite_false] at size
      apply spread_six
      cases p <;> simp only [Bool.false_eq_true,ite_true,ite_false] at initial <;> omega
    | true =>
      have plain : p=false := ok.1.resolve_right (fun b => Bool.false_ne_true (b.symm.trans mark))
      simp only [plain,Bool.false_eq_true,ite_false] at initial
      simp only [mark,ite_true] at size
      exact spread_five _ (by omega)

theorem ordinary_five (t : Bool) (U : Colours) (ls : List Letter) (ok : Legal false ls) (big : 6≤U.card) :
    5≤(ordinary t U ls).card := by
  have h := ordinary_bound t false U ls ok big
  by_cases marked : lastFlag false ls=true
  · simpa only [ite_eq_left marked] using h
  · rw [ite_eq_right marked] at h
    omega

theorem ordinary_sound {L : ℕ → Colours} {t : Bool} {rows : List (ℕ × Bool)} {ls : List Letter}
    (read : Reads L t rows ls) {U Z : Colours} (start : U ⊆ Z) :
    ordinary t U ls ⊆ OpenWord.front L rows Z := by
  induction rows generalizing ls t U Z with
  | nil => cases ls with | nil => exact start | cons => exact read.elim
  | cons row rows ih =>
    obtain ⟨v,sg⟩ := row
    cases ls with
    | nil => exact read.elim
    | cons l ls =>
      obtain ⟨rfl,off,rest⟩ := read
      apply ih rest
      intro x hx
      obtain ⟨y,fit,edge⟩ := mem_spread.1 hx
      exact mem_spread.2 ⟨y,mem_inter.2 ⟨start (mem_inter.1 fit).1,off (mem_inter.1 fit).2⟩,edge⟩

end Seven.OneOpen
