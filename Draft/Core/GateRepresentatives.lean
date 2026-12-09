module

public import Draft.Core.GateRequestIndex

@[expose] public section

/-!
# Naming coincident boundary slots by their first occurrences

The first slot of each physical name is its canonical representative.
Unused numbers receive fresh natural names, giving a global injection
from the numbered request domain while preserving every actual contact.
-/

namespace Seven.GateTable

open Finset

def portList (ks : List Kind) : List Port :=
  (List.finRange ks.length).flatMap fun i => .first i.val :: if ks[i.val]=.run then [.last i.val] else []

theorem proper_of_list {ks : List Kind} {p : Port} (hp : p ∈ portList ks) : p.Proper ks := by
  obtain ⟨i,_,mem⟩ := List.mem_flatMap.1 hp
  rcases List.mem_cons.1 mem with rfl | tail
  · exact i.isLt
  · split at tail
    · rename_i run
      obtain rfl : p=.last i.val := List.mem_singleton.1 tail
      simp only [Port.Proper,List.getElem?_eq_getElem i.isLt,run]
    · simp at tail

theorem proper_in_list {ks : List Kind} {p : Port} (h : p.Proper ks) : p ∈ portList ks := by
  cases p with
  | first i =>
    exact List.mem_flatMap.2 ⟨⟨i,h⟩,List.mem_finRange _,List.mem_cons_self⟩
  | last i =>
    obtain ⟨idx,atIndex⟩ := List.getElem?_eq_some_iff.1 h
    refine List.mem_flatMap.2 ⟨⟨i,idx⟩,List.mem_finRange _,List.mem_cons_of_mem _ ?_⟩
    simp [atIndex]

abbrev Slot (ks : List Kind) := Fin (portList ks).length

def Slot.port {ks : List Kind} (i : Slot ks) : Port := (portList ks)[i.val]

theorem Slot.proper {ks : List Kind} (i : Slot ks) : i.port.Proper ks := proper_of_list (List.getElem_mem i.isLt)

namespace Representatives

variable {n : ℕ} (name : Fin n → ℕ)

def rep (i : Fin n) : Fin n := ⟨(List.ofFn name).idxOf (name i),by
  have h : name i ∈ List.ofFn name := List.mem_ofFn.2 ⟨i,rfl⟩
  simpa only [List.length_ofFn] using List.idxOf_lt_length_of_mem h⟩

theorem lookup (i : Fin n) : name (rep name i)=name i := by
  have h := List.idxOf_lt_length_of_mem (List.mem_ofFn.2 ⟨i,rfl⟩ : name i ∈ List.ofFn name)
  have eq := List.getElem_idxOf h
  simpa only [List.getElem_ofFn,rep] using eq

theorem fixed (i : Fin n) : rep name (rep name i)=rep name i := by
  apply Fin.ext
  change (List.ofFn name).idxOf (name (rep name i))=(List.ofFn name).idxOf (name i)
  rw [lookup name i]

theorem same (i j : Fin n) : rep name i=rep name j ↔ name i=name j := by
  constructor
  · intro eq
    exact (lookup name i).symm.trans ((congrArg name eq).trans (lookup name j))
  · intro eq
    apply Fin.ext
    change (List.ofFn name).idxOf (name i)=(List.ofFn name).idxOf (name j)
    rw [eq]

def place (i : Fin n) : ℕ :=
  if rep name i=i then name i else (Finset.univ.sup name)+1+i.val

theorem place_rep (i : Fin n) : place name (rep name i)=name i := by simp [place,fixed,lookup]

theorem injective : Function.Injective (place name) := by
  intro i j equal
  have one : name i ≤ Finset.univ.sup name := le_sup (f:=name) (mem_univ i)
  have two : name j ≤ Finset.univ.sup name := le_sup (f:=name) (mem_univ j)
  by_cases a : rep name i=i <;> by_cases b : rep name j=j
  · rw [place,ite_eq_left a,place,ite_eq_left b] at equal
    exact a.symm.trans (((same name i j).2 equal).trans b)
  · rw [place,ite_eq_left a,place,ite_eq_right b] at equal
    omega
  · rw [place,ite_eq_right a,place,ite_eq_left b] at equal
    omega
  · rw [place,ite_eq_right a,place,ite_eq_right b] at equal
    exact Fin.ext (by omega)

private theorem first_in_list (xs : List ℕ) (i : ℕ) (hi : i < xs.length) : xs.idxOf xs[i] ≤ i := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons a xs ih =>
    cases i with
    | zero => simp
    | succ i =>
      let inTail : i < xs.length := Nat.lt_of_succ_lt_succ hi
      by_cases hit : a=xs[i]
      · rw [List.getElem_cons_succ,List.idxOf_cons_eq _ hit]
        exact Nat.zero_le _
      · rw [List.getElem_cons_succ,List.idxOf_cons_ne _ hit]
        exact Nat.succ_le_succ (ih i inTail)

/-- When slots are read from left to right, their classes have already
appeared or are introduced at the current slot. -/
theorem first_lt (i : Fin n) : (rep name i).val ≤ i.val := by
  let xs := List.ofFn name
  have idx : i.val < xs.length := by simp [xs]
  have eq : xs[i.val]=name i := by simp [xs]
  have h := first_in_list xs i.val idx
  rwa [eq] at h

end Representatives
end Seven.GateTable
