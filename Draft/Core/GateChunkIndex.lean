module

public import Draft.Core.GateChunkBits
public import Draft.Core.GateBitSemantics

@[expose] public section

/-!
# Splitting an actual boundary index at a fixed prefix length

The prefixes are numbered in their own mixed radix; the remaining digits
occupy one contiguous block of the full index. The same calculation reads
the current digit in the numerical fibre checker.
-/

namespace Seven.GateBits

open GateTable

variable {signs : Option ℕ}

@[simp] theorem bases_length (cs : List Cell) (j : ℕ) : (bases signs j cs).length=cs.length := by
  induction cs generalizing j with
  | nil => rfl
  | cons c cs ih => simp [bases,ih]

theorem bases_take (cs : List Cell) (j k : ℕ) : bases signs j (cs.take k)=(bases signs j cs).take k := by
  induction k generalizing cs j with
  | zero => simp [bases]
  | succ k ih => cases cs with
    | nil => rfl
    | cons c cs => simp [bases,ih]

theorem bases_drop (cs : List Cell) (j k : ℕ) : bases signs (j+k) (cs.drop k)=(bases signs j cs).drop k := by
  induction k generalizing cs j with
  | zero => simp
  | succ k ih => cases cs with
    | nil => rfl
    | cons c cs => simpa only [bases,List.drop_succ_cons,show j+(k+1)=j+1+k by omega] using ih cs (j+1)

private theorem size_append (a b : List ℕ) : Slice.size (a++b)=Slice.size a*Slice.size b := by
  induction a with
  | nil => simp [Slice.size]
  | cons n a ih => simp [Slice.size,ih,Nat.mul_assoc]

private theorem widths (cs : List Cell) (j k : ℕ) :
    Slice.size (bases signs j cs)=Slice.size (bases signs j (cs.take k))*Slice.size (bases signs (j+k) (cs.drop k)) := by
  rw [bases_take,bases_drop,←size_append,List.take_append_drop]

theorem index_split (O : Outside) (cs : List Cell) (j k : ℕ) :
    index signs O j cs=index signs O j (cs.take k)*Slice.size (bases signs (j+k) (cs.drop k))+
      index signs O (j+k) (cs.drop k) := by
  induction k generalizing cs j with
  | zero => simp [index]
  | succ k ih => cases cs with
    | nil => simp [index,bases,Slice.size]
    | cons c cs =>
      simp only [List.take_succ_cons,List.drop_succ_cons,index,show j+(k+1)=j+1+k by omega]
      rw [ih cs (j+1),widths cs (j+1) k]
      ring

private theorem decode_head {v w z : ℕ} (hz : z < w) : (v*w+z)/w=v ∧ (v*w+z)%w=z := by
  refine ⟨?_,Nat.mul_add_mod_of_lt hz⟩
  rw [Nat.mul_comm v w,Nat.mul_add_div (by omega),Nat.div_eq_of_lt hz,Nat.add_zero]

theorem fibre_fits {O : Outside} {w : ℕ} (zero : O.first 0=0) (j k : ℕ) (cs : List Cell) (enough : k ≤ cs.length)
    (sync : aligned signs O j cs)
    (good : (fibre signs w j k (index signs O j (cs.take k)) cs).testBit (index signs O (j+k) (cs.drop k))=true) :
    fits O (colour w) j cs := by
  induction k generalizing cs j with
  | zero =>
    exact rectangle_fits zero sync (by simpa [fibre] using good)
  | succ k ih =>
    cases cs with
    | nil => simp at enough
    | cons c cs =>
      have low := index_lt signs O (j+1) (cs.take k) zero
      simp only [List.take_succ_cons,List.drop_succ_cons,index,fibre,←bases_take] at good
      have div : (c.digit signs O j*Slice.size (bases signs (j+1) (cs.take k))+index signs O (j+1) (cs.take k)) /
          Slice.size (bases signs (j+1) (cs.take k))=c.digit signs O j := (decode_head (v:=c.digit signs O j) low).1
      have md := (decode_head (v:=c.digit signs O j) low).2
      rw [div,md] at good
      cases live : (c.allowed signs j w).testBit (c.digit signs O j) with
      | false => simp [live] at good
      | true =>
        rw [ite_eq_left live] at good
        exact ⟨(c.allowed_bit signs O j w zero sync.1).1 live,
          ih (j+1) cs (by simpa using enough) sync.2 (by simpa only [show j+1+k=j+(k+1) by omega] using good)⟩

end Seven.GateBits
