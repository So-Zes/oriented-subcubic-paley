module

public import Draft.Core.GateChunkBits

@[expose] public section

/-! # Reading a numbered exception directly from its sixty-word blocks -/

namespace Seven.GateSheet

/-- Complete blocks contain sixty fields. The final literal records its own field count. -/
structure ExceptionBlocks where
  bits : Nat
  main : Array Nat
  tail : Nat
  last : Nat

namespace ExceptionBlocks

def size (p : ExceptionBlocks) : Nat := 60*p.main.size+p.tail

def field (bits word i : Nat) : Nat := (word >>> (bits*i)) &&& ((1 <<< bits)-1)

def words (p : ExceptionBlocks) : List Nat :=
  (p.main.toList.map (GateBits.wordBlock p.bits 60) ++ [GateBits.wordBlock p.bits p.tail p.last]).foldl (·++·) []

def read (p : ExceptionBlocks) (i : Nat) : Nat :=
  if i < 60*p.main.size then field p.bits p.main[i/60]! (i%60)
  else field p.bits p.last (i-60*p.main.size)

private def blocks (bits tail last : Nat) : List Nat → List Nat
  | [] => GateBits.wordBlock bits tail last
  | z :: zs => GateBits.wordBlock bits 60 z ++ blocks bits tail last zs

private theorem folded (bits tail last : Nat) (zs acc : List Nat) :
    (zs.map (GateBits.wordBlock bits 60) ++ [GateBits.wordBlock bits tail last]).foldl (·++·) acc =
    acc ++ blocks bits tail last zs := by
  induction zs generalizing acc with
  | nil => rfl
  | cons z zs ih =>
    exact (ih (acc++GateBits.wordBlock bits 60 z)).trans (List.append_assoc _ _ _)

private theorem expression (p : ExceptionBlocks) : p.words = blocks p.bits p.tail p.last p.main.toList :=
  folded _ _ _ _ []

private theorem field_length (bits n z : Nat) : (GateBits.wordBlock bits n z).length=n := by
  simp only [GateBits.wordBlock,List.length_map,List.length_range]

private theorem field_read (bits n z i : Nat) (inside : i<n) :
    (GateBits.wordBlock bits n z)[i]? = some (field bits z i) := by
  simp only [GateBits.wordBlock,List.getElem?_map,List.getElem?_range inside,Option.map_some,field]

private theorem block_length (bits tail last : Nat) (zs : List Nat) :
    (blocks bits tail last zs).length=60*zs.length+tail := by
  induction zs with
  | nil => simp [blocks,field_length]
  | cons z zs ih => rw [blocks,List.length_append,field_length,ih,List.length_cons]; omega

theorem words_length (p : ExceptionBlocks) : p.words.length=p.size := by
  rw [expression,block_length]
  rfl

private theorem main_read (bits tail last : Nat) (zs : List Nat) (j t : Nat)
    (hj : j < zs.length) (ht : t<60) :
    (blocks bits tail last zs)[60*j+t]? = some (field bits zs[j] t) := by
  induction zs generalizing j with
  | nil => simp at hj
  | cons z zs ih =>
    cases j with
    | zero =>
      rw [Nat.mul_zero,Nat.zero_add,blocks]
      rw [List.getElem?_append_left (by rw [field_length]; exact ht)]
      exact field_read _ _ _ _ ht
    | succ j =>
      change (GateBits.wordBlock bits 60 z ++ blocks bits tail last zs)[60*(j+1)+t]? = _
      rw [List.getElem?_append_right (by rw [field_length]; omega),field_length]
      have index : 60*(j+1)+t-60=60*j+t := by omega
      rw [index]
      exact ih j (Nat.lt_of_succ_lt_succ hj)

private theorem tail_read (bits tail last : Nat) (zs : List Nat) (i : Nat) (hi : i<tail) :
    (blocks bits tail last zs)[60*zs.length+i]? = some (field bits last i) := by
  induction zs with
  | nil => simpa only [blocks,List.length_nil,Nat.mul_zero,Nat.zero_add] using field_read bits tail last i hi
  | cons z zs ih =>
    change (GateBits.wordBlock bits 60 z ++ blocks bits tail last zs)[60*(zs.length+1)+i]? = _
    rw [List.getElem?_append_right (by rw [field_length]; omega),field_length]
    have index : 60*(zs.length+1)+i-60=60*zs.length+i := by omega
    rwa [index]

theorem lookup (p : ExceptionBlocks) {i : Nat} (hi : i<p.size) : p.words[i]? = some (p.read i) := by
  rw [expression]
  by_cases before : i < 60*p.main.size
  · have ix : i/60 < p.main.size := by omega
    have same := main_read p.bits p.tail p.last p.main.toList (i/60) (i%60) ix (by omega)
    have k : 60*(i/60)+i%60=i := by omega
    rw [k] at same
    simpa only [read,ite_eq_left before,getElem!_pos p.main (i/60) ix,Array.getElem_toList] using same
  · have t : i-60*p.main.size < p.tail := by unfold size at hi; omega
    have same := tail_read p.bits p.tail p.last p.main.toList (i-60*p.main.size) t
    have k : 60*p.main.size+(i-60*p.main.size)=i := by omega
    simpa only [read,ite_eq_right before,Array.length_toList,k] using same

end ExceptionBlocks
end Seven.GateSheet
