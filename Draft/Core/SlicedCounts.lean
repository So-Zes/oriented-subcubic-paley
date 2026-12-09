module

public import Mathlib.Data.Nat.Bitwise

@[expose] public section

/-!
# Cardinality bounds on simultaneous boundary assignments

Each input column is a bit set of exterior assignments. A binary counter
in each bit position counts the columns containing that assignment.
A small explicitly listed relation can serve as the remaining witness
on assignments where the cardinality bound is not met.
-/

namespace Seven.SlicedCounts

def val (j : ℕ) : List ℕ → ℕ
  | [] => 0
  | w::ws => (w.testBit j).toNat + 2 * val j ws

def bump (m : ℕ) : List ℕ → List ℕ
  | [] => [m]
  | w::ws => if m=0 then w::ws else (w ^^^ m)::bump (w &&& m) ws

theorem bump_val (j m : ℕ) (ws : List ℕ) : val j (bump m ws) = val j ws + (m.testBit j).toNat := by
  induction ws generalizing m with
  | nil => simp [bump,val]
  | cons w ws ih =>
    by_cases zero : m=0
    · simp [bump,zero]
    · simp only [bump,ite_eq_right zero,val,ih,Nat.testBit_xor,Nat.testBit_and]
      cases a : w.testBit j <;> cases b : m.testBit j <;> simp <;> omega

def counts : List ℕ → List ℕ
  | [] => []
  | w::ws => bump w (counts ws)

def tally {ι : Type*} (p : ι → Bool) (xs : List ι) := (xs.map fun i => (p i).toNat).sum

theorem counts_val (j : ℕ) (ws : List ℕ) : val j (counts ws) = tally (fun w : ℕ => w.testBit j) ws := by
  induction ws with
  | nil => rfl
  | cons w ws ih => simp only [counts,bump_val,ih,tally,List.map_cons,List.sum_cons]; omega

def ge (full k : ℕ) : List ℕ → ℕ
  | [] => if k = 0 then full else 0
  | d::ds => if k%2=0 then ge full (k/2) ds else ge full (k/2+1) ds ||| (d &&& ge full (k/2) ds)

theorem ge_bit {full j : ℕ} (on : full.testBit j = true) (k : ℕ) (ws : List ℕ) :
    (ge full k ws).testBit j = true ↔ k ≤ val j ws := by
  induction ws generalizing k with
  | nil => cases k <;> simp [ge,val,on]
  | cons w ws ih =>
    have mod := Nat.mod_add_div k 2
    by_cases even : k%2=0
    · simp only [ge,ite_eq_left even,ih,val]
      cases h : w.testBit j <;> simp <;> omega
    · simp only [ge,ite_eq_right even,Nat.testBit_or,Nat.testBit_and,Bool.or_eq_true,Bool.and_eq_true,ih,val]
      cases h : w.testBit j <;> simp <;> omega

def contains (full word : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => full
  | (i,r)::rest => if word.testBit i then r &&& contains full word rest else contains full word rest

theorem contains_bit {full j : ℕ} (on : full.testBit j = true) (word : ℕ) (rows : List (ℕ × ℕ)) :
    (contains full word rows).testBit j = true ↔
      ∀ p ∈ rows, word.testBit p.1 = true → p.2.testBit j = true := by
  induction rows with
  | nil => simp [contains,on]
  | cons p rows ih =>
    obtain ⟨i,r⟩ := p
    cases h : word.testBit i <;> simp [contains,h,Nat.testBit_and,ih]

def anyMask {ι : Type*} (f : ι → ℕ) : List ι → ℕ
  | [] => 0
  | x::xs => f x ||| anyMask f xs

theorem any_bit {ι : Type*} (f : ι → ℕ) (xs : List ι) (j : ℕ) :
    (anyMask f xs).testBit j = true ↔ ∃ x ∈ xs, (f x).testBit j = true := by
  induction xs with
  | nil => simp [anyMask]
  | cons x xs ih => simp [anyMask,Nat.testBit_or,ih]

def quality (full min : ℕ) (bank : List ℕ) (rows : List (ℕ × ℕ)) : Bool :=
  (ge full min (counts (rows.map Prod.snd)) ||| anyMask (fun t => contains full t rows) bank) == full

def Qualifies {ι : Type*} (xs : List ι) (key : ι → ℕ) (p : ι → Bool) (min : ℕ) (bank : List ℕ) : Prop :=
  min ≤ tally p xs ∨ ∃ w ∈ bank, ∀ i ∈ xs, w.testBit (key i) = true → p i = true

theorem quality_sound {ι : Type*} (xs : List ι) (key c : ι → ℕ) (j full min : ℕ) (on : full.testBit j = true)
    (bank : List ℕ) (ok : quality full min bank (xs.map fun i => (key i,c i)) = true) :
    Qualifies xs key (fun x => (c x).testBit j) min bank := by
  have eq := congrArg (fun v : ℕ => v.testBit j) (beq_iff_eq.1 ok)
  simp only [Nat.testBit_or,on,Bool.or_eq_true,ge_bit on,counts_val,any_bit] at eq
  rcases eq with high | ⟨w,hw,good⟩
  · left
    simpa only [tally,List.map_map,Function.comp_def] using high
  · exact Or.inr ⟨w,hw,fun i hi => (contains_bit on w _).1 good _ (List.mem_map_of_mem hi)⟩

theorem meet_of_sum {ι : Type*} (xs : List ι) (p q : ι → Bool)
    (enough : xs.length < tally p xs + tally q xs) : ∃ i ∈ xs, p i = true ∧ q i = true := by
  induction xs with
  | nil => simp [tally] at enough
  | cons i xs ih =>
    by_cases hit : p i = true ∧ q i = true
    · exact ⟨i,List.mem_cons_self,hit⟩
    · have limit : (p i).toNat + (q i).toNat ≤ 1 := by
        cases a : p i <;> cases b : q i <;> simp_all
      simp only [tally,List.map_cons,List.sum_cons,List.length_cons] at enough
      obtain ⟨a,ha,good⟩ := ih (by unfold tally; omega)
      exact ⟨a,List.mem_cons_of_mem i ha,good⟩

end Seven.SlicedCounts
