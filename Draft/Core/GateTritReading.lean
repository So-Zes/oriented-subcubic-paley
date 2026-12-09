module

public import Draft.Core.GateBucketRead

@[expose] public section

/-! # Reading a guarded mode pattern at its little-endian ternary number -/

namespace Seven.GateModeBits

def word : List Nat → Nat
  | [] => 0
  | d::ds => d+3*word ds

def encode (ds : List Nat) : Nat := Slice.enc (rad ds.length) (fun i => ds.getD i 0)

@[simp] theorem size_rad (n : Nat) : Slice.size (rad n)=3^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change 3 * Slice.size (rad n) = 3^(n+1)
    rw [ih, Nat.pow_succ, Nat.mul_comm]

private theorem encode_cons (d : Nat) (ds : List Nat) : encode (d::ds)=d*3^ds.length+encode ds := by
  simp only [encode,rad,List.length_cons,List.replicate_succ,Slice.enc,List.getD_cons_zero,List.getD_cons_succ]
  rw [show Slice.size (List.replicate ds.length 3)=3^ds.length from size_rad _]

private theorem encode_last (ds : List Nat) (d : Nat) : encode (ds++[d])=3*encode ds+d := by
  induction ds with
  | nil => simp [encode,rad,Slice.enc,Slice.size]
  | cons a ds ih =>
    rw [List.cons_append,encode_cons,encode_cons,ih]
    simp only [List.length_append,List.length_singleton,Nat.pow_succ]
    simp [Nat.mul_add,Nat.add_assoc,Nat.mul_comm,Nat.mul_left_comm]

theorem reverse_encode (ds : List Nat) : encode ds.reverse=word ds := by
  induction ds with
  | nil => rfl
  | cons d ds ih => simp only [List.reverse_cons,encode_last,ih,word,Nat.add_comm]

theorem valid_digits (xs : List Nat) (small : ∀ d ∈ xs, d < 3) :
    Slice.Ok (rad xs.length) (fun j => xs.getD j 0) := by
  intro j hj
  have bound : j < xs.length := by simpa [rad] using hj
  simpa [rad,List.getD_eq_getElem?_getD,bound] using small xs[j] (List.getElem_mem bound)

theorem in_universe {xs : List Nat} (small : ∀ d ∈ xs, d < 3) : (full xs.length).testBit (word xs)=true := by
  rw [←reverse_encode]
  have check := Slice.ones_bit (valid_digits xs.reverse (fun _ h => small _ (List.mem_reverse.1 h)))
  simpa only [full,encode,List.length_reverse] using check

theorem axis_at {xs : List Nat} (small : ∀ d ∈ xs, d < 3) (i : Nat) (hi : i < xs.length) (d : Nat) :
    (axis xs.length i d).testBit (word xs)=decide (d=xs[i]) := by
  let j := xs.length-1-i
  have hj : j < xs.length := by dsimp [j]; omega
  have rev : j < xs.reverse.length := by simpa using hj
  have reindex : xs.length-1-j=i := by dsimp [j]; omega
  have found : xs.reverse.getD j 0=xs[i] := by
    simp only [List.getD_eq_getElem?_getD, getElem?_pos xs.reverse j rev, Option.getD_some,
      List.getElem_reverse, reindex]
  rw [axis,←reverse_encode]
  have good := valid_digits xs.reverse (fun _ h => small _ (List.mem_reverse.1 h))
  have bit := Slice.dig_bit (1 <<< d) good (j:=j) (by simpa [rad] using rev)
  rw [Nat.one_shiftLeft,Nat.testBit_two_pow,found] at bit
  simpa only [j,encode,List.length_reverse,Nat.one_shiftLeft] using bit

/-- A set bit in a guarded cycle mask fixes every non-wildcard edge. -/
theorem masked {xs : List Nat} (small : ∀ d ∈ xs, d < 3) {g : Nat}
    (hit : (mask xs.length g).testBit (word xs)=true) (i : Nat) (hi : i < xs.length) :
    required g i=0 ∨ required g i=1+xs[i] := by
  let step (j a : Nat) := if required g j=0 then a else a &&& axis xs.length j (required g j-1)
  have fromList (js : List Nat) (live : (js.foldr step (full xs.length)).testBit (word xs)=true) (mem : i ∈ js) :
      required g i=0 ∨ required g i=1+xs[i] := by
    induction js with
    | nil => simp at mem
    | cons j rest ih =>
      by_cases wild : required g j=0
      · rw [List.foldr_cons,show step j _=rest.foldr step (full xs.length) by simp [step,wild]] at live
        rcases List.mem_cons.1 mem with rfl | next
        · exact Or.inl wild
        · exact ih live next
      · rw [List.foldr_cons,show step j _=rest.foldr step (full xs.length) &&& axis xs.length j (required g j-1) by simp [step,wild],
          Nat.testBit_and,Bool.and_eq_true] at live
        rcases List.mem_cons.1 mem with eq | next
        · subst j
          have q := of_decide_eq_true ((axis_at small i hi _).symm.trans live.2)
          exact Or.inr (by omega)
        · exact ih live.1 next
  exact fromList _ hit (List.mem_range.2 hi)

end Seven.GateModeBits
