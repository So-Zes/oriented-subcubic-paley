module

public import Draft.Core.GateBits
public import Draft.Core.GateReading

@[expose] public section

/-!
# Reading fixed and free directions in the numerical gate checker

On a signed row the digit of an ordinary contact is just its colour. A
paired contact keeps both outer colours in their given order. The first
colour is zero for both kinds of row.
-/

namespace Seven.GateBits

open GateTable

def Cell.digit (c : Cell) (signs : Option ℕ) (O : Outside) (j : ℕ) : ℕ :=
  if signs.isSome && decide (c.kind≠.run) then (O.first j).val else c.kind.digit O j

theorem Cell.base_none (c : Cell) (j : ℕ) : c.base none j=c.kind.base j := by
  obtain ⟨k,x,y⟩ := c
  cases k <;> by_cases first : j=0 <;> simp [base,Kind.base,first]

theorem Cell.digit_lt (c : Cell) (signs : Option ℕ) (O : Outside) (j : ℕ) (zero : O.first 0=0) :
    c.digit signs O j < c.base signs j := by
  obtain ⟨k,x,y⟩ := c
  cases signs with
  | none => simpa [digit,Cell.base_none] using k.digit_lt O j
  | some s =>
    by_cases first : j=0
    · subst j
      cases k with
      | tip | mark => simp [digit,base,zero]
      | run => simp [digit,base,Kind.digit]
    · cases k with
      | tip | mark => simp [digit,base,first]
      | run => simpa [digit,base,Kind.base,first] using Kind.run.digit_lt O j

theorem Cell.local_eq (c : Cell) (w : ℕ) : c.local w=c.kind.mask (colour w c.left) (colour w c.right) := by
  obtain ⟨k,x,y⟩ := c
  cases k <;> rfl

private theorem loose_mask (c : Cell) (j w : ℕ) : c.allowed none j w=c.kind.atPort j (colour w c.left) (colour w c.right) := by
  obtain ⟨k,x,y⟩ := c
  cases k <;> by_cases first : j=0 <;> simp [Cell.allowed,Cell.local_eq,Kind.atPort,atZero,first]

private theorem after_sign (mask j : ℕ) (w : Fin 7) (s : Bool) (zero : j=0 → w=0) :
    ((mask >>> (7*s.toNat)) &&& (if j=0 then 1 else 127)).testBit w.val=mask.testBit (signed s w) := by
  have high : ∀ c : Fin 7, (127 : ℕ).testBit c.val=true := by decide +kernel
  rw [Nat.testBit_and,Nat.testBit_shiftRight]
  by_cases first : j=0
  · rw [ite_eq_left first,zero first]
    simp [signed]
  · simp only [ite_eq_right first,high,Bool.and_true,signed,Nat.add_comm]

theorem Cell.allowed_bit (c : Cell) (signs : Option ℕ) (O : Outside) (j w : ℕ) (zero : O.first 0=0)
    (known : ∀ s, signs=some s → c.kind≠.run → s.testBit j=O.toward j) :
    (c.allowed signs j w).testBit (c.digit signs O j)=true ↔ c.kind.Fits O j (colour w c.left) (colour w c.right) := by
  cases signs with
  | none => simpa [Cell.digit,loose_mask] using c.kind.port_bit O j zero (colour w c.left) (colour w c.right)
  | some s =>
    obtain ⟨k,x,y⟩ := c
    have first : j=0 → O.first j=0 := fun h => h ▸ zero
    cases k with
    | tip =>
      change (((tips[(colour w x).val]! >>> (7*(s.testBit j).toNat)) &&& (if j=0 then 1 else 127)).testBit
        (O.first j).val=true) ↔ _
      rw [known s rfl (show Kind.tip ≠ .run by decide),after_sign _ j _ _ first]
      exact tip_bit _ _ _
    | mark =>
      change (((marks[paired (colour w x) (colour w y)]! >>> (7*(s.testBit j).toNat)) &&&
        (if j=0 then 1 else 127)).testBit (O.first j).val=true) ↔ _
      rw [known s rfl (show Kind.mark ≠ .run by decide),after_sign _ j _ _ first]
      exact mark_bit _ _ _ _
    | run =>
      have eq : (Cell.mk .run x y).allowed (some s) j w=(Cell.mk .run x y).allowed none j w := rfl
      rw [eq,loose_mask]
      exact Kind.run.port_bit O j zero _ _

def index (signs : Option ℕ) (O : Outside) (j : ℕ) : List Cell → ℕ
  | [] => 0
  | c::cs => c.digit signs O j * Slice.size (bases signs (j+1) cs)+index signs O (j+1) cs

theorem index_lt (signs : Option ℕ) (O : Outside) (j : ℕ) (cs : List Cell) (zero : O.first 0=0) :
    index signs O j cs < Slice.size (bases signs j cs) := by
  induction cs generalizing j with
  | nil => exact (by decide : 0 < 1)
  | cons c cs ih =>
    have tail := ih (j+1)
    have bound := Nat.mul_le_mul_right (Slice.size (bases signs (j+1) cs)) (c.digit_lt signs O j zero)
    rw [Nat.succ_mul] at bound
    change _+_ < c.base signs j * Slice.size (bases signs (j+1) cs)
    omega

private theorem rectangle_lt (signs : Option ℕ) (w j : ℕ) (cs : List Cell) : rectangle signs w j cs < 2^Slice.size (bases signs j cs) := by
  induction cs generalizing j with
  | nil => exact (by decide : 1 < 2^1)
  | cons c cs ih => exact Slice.copies_lt _ (ih (j+1)) _

def aligned (signs : Option ℕ) (O : Outside) (j : ℕ) : List Cell → Prop
  | [] => True
  | c::cs => (∀ s, signs=some s → c.kind≠.run → s.testBit j=O.toward j) ∧ aligned signs O (j+1) cs

def fits (O : Outside) (c : ℕ → Fin 7) (j : ℕ) : List Cell → Prop
  | [] => True
  | a::rest => a.kind.Fits O j (c a.left) (c a.right) ∧ fits O c (j+1) rest

theorem rectangle_fits {signs : Option ℕ} {O : Outside} {w j : ℕ} {cs : List Cell} (zero : O.first 0=0)
    (known : aligned signs O j cs) (bit : (rectangle signs w j cs).testBit (index signs O j cs)=true) : fits O (colour w) j cs := by
  induction cs generalizing j with
  | nil => trivial
  | cons c cs ih =>
    rw [rectangle,index,Slice.copies_bit _ (rectangle_lt ..) (index_lt signs O _ cs zero) (c.digit_lt signs O j zero),
      Bool.and_eq_true] at bit
    exact ⟨(c.allowed_bit signs O j w zero known.1).1 bit.1,ih known.2 bit.2⟩

theorem exception_bit (bad : List ℕ) (k : ℕ) : (errors bad).testBit k=true ↔ k ∈ bad := by
  induction bad with
  | nil => simp [errors]
  | cons b bs ih =>
    rw [errors,Nat.testBit_or,Bool.or_eq_true,Nat.one_shiftLeft,Nat.testBit_two_pow,decide_eq_true_eq,ih,List.mem_cons]
    exact or_congr eq_comm Iff.rfl

theorem read {signs : Option ℕ} {edges : List (ℕ × ℕ)} {cs : List Cell} {ws bad : List ℕ}
    (table : covering signs edges cs ws ||| errors bad=full signs cs) (O : Outside) (zero : O.first 0=0)
    (known : aligned signs O 0 cs) (clear : index signs O 0 cs ∉ bad) :
    ∃ c : ℕ → Fin 7, (∀ e ∈ edges, paley (c e.1) (c e.2)) ∧ fits O c 0 cs := by
  let k := index signs O 0 cs
  have indexBound : k < Slice.size (bases signs 0 cs) := index_lt signs O 0 cs zero
  have all := congrArg (fun u : ℕ => u.testBit k) table
  change (covering signs edges cs ws ||| errors bad).testBit k=(2^Slice.size (bases signs 0 cs)-1).testBit k at all
  rw [Nat.testBit_or,Nat.testBit_two_pow_sub_one,decide_eq_true indexBound,Bool.or_eq_true] at all
  have existsBit := all.resolve_right (fun hit => clear ((exception_bit _ _).1 hit))
  clear table all
  induction ws with
  | nil => simp [covering] at existsBit
  | cons w ws ih =>
    rw [covering,Nat.testBit_or,Bool.or_eq_true] at existsBit
    rcases existsBit with hit|other
    · by_cases usable : direct edges w=true
      · rw [ite_eq_left usable] at hit
        exact ⟨colour w,fun e he => (palette_arc_iff ..).1 (List.all_eq_true.1 usable e he),rectangle_fits zero known hit⟩
      · simp [usable] at hit
    · exact ih other

end Seven.GateBits
