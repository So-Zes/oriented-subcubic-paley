module

public import Draft.Core.BlockingDichotomy

@[expose] public section

/-!
# Cyclic coordinates on a clean blocking cycle

An index is taken modulo the actual cycle length. Both the edge across
the end of the original list and its inverse are included when locating
all neighbours at an indexed site.
-/

namespace Seven.CleanWindow

variable {k : ℕ}
abbrev Site (k : ℕ) := Fin (k+5)

private def atSite {α : Type*} (l : List α) (size : l.length = k+5) (i : Site k) : α :=
  l[i.val]'(by omega)

private theorem round_first {α : Type*} (r : α) (l : List α) (size : (r::l).length = k+5)
    (i : Site k) : ((r::l) ++ [r])[i.val]? = some (atSite (r::l) size i) := by
  rw [List.getElem?_append_left (by omega),List.getElem?_eq_getElem (by omega)]
  rfl

private theorem round_next {α : Type*} (r : α) (l : List α) (size : (r::l).length = k+5)
    (i : Site k) : ((r::l) ++ [r])[i.val+1]? = some (atSite (r::l) size (i+1)) := by
  have pos : 1 < k+5 := by omega
  have val : (i+1).val = (i.val+1) % (k+5) := by simp [Fin.val_add,Nat.mod_eq_of_lt pos]
  by_cases h : i.val+1 < k+5
  · rw [List.getElem?_append_left (by omega),List.getElem?_eq_getElem (by omega)]
    simp [atSite,val,Nat.mod_eq_of_lt h]
  · have eq : i.val+1 = (r::l).length := by omega
    rw [List.getElem?_append_right (by omega),eq,Nat.sub_self]
    have last : (i+1 : Site k) = 0 := Fin.ext (by simp [val,eq,size])
    rw [last]
    rfl

private theorem round_infix {α : Type*} {r u v : α} {l : List α} (size : (r::l).length = k+5) :
    [u,v] <:+: ((r::l) ++ [r]) ↔ ∃ i : Site k,
      atSite (r::l) size i = u ∧ atSite (r::l) size (i+1) = v := by
  rw [List.infix_iff_getElem?]
  constructor
  · rintro ⟨t,limit,values⟩
    simp only [List.length_cons,List.length_nil,List.length_append] at limit size
    let i : Site k := ⟨t,by omega⟩
    have first := (round_first r l size i).symm.trans (by
      simpa only [Nat.zero_add,List.getElem_cons_zero] using values 0 (by change 0 < 2; decide))
    have next := (round_next r l size i).symm.trans (by
      simpa only [Nat.add_comm 1,List.getElem_cons_succ,List.getElem_cons_zero] using values 1 (by change 1 < 2; decide))
    exact ⟨i,Option.some.inj first,Option.some.inj next⟩
  · rintro ⟨i,rfl,rfl⟩
    refine ⟨i.val,?_,?_⟩
    · simp only [List.length_cons,List.length_nil,List.length_append] at size ⊢
      omega
    · intro j hj
      change j < 2 at hj
      interval_cases j
      · simpa only [Nat.zero_add,List.getElem_cons_zero] using round_first r l size i
      · simpa only [Nat.add_comm 1,List.getElem_cons_succ,List.getElem_cons_zero] using round_next r l size i

/-- Names and oriented incidences of all the sites and their exterior origins. -/
structure CycleChart (G : Finset (ℕ × ℕ)) (K : Finset ℕ) (s : Bool) (k : ℕ) where
  v : Site k → ℕ
  o : Site k → ℕ
  inj : Function.Injective v
  listed : ∀ w, w ∈ K ↔ ∃ i, v i = w
  along : ∀ i, SArc G s (v i) (v (i+1))
  star : ∀ i, Star G (v i) (v (i-1)) (v (i+1)) (o i)
  outside : ∀ i, o i ∉ K
  spoke : ∀ i, SArc G (!s) (v i) (o i)
  smooth : ∀ i, ¬ Blocks G (o i) (v i)

private theorem distinct_sides (i : Site k) : i-1 ≠ i+1 := by
  intro eq
  have same := congrArg (fun a : Site k => a+1) eq
  change (i-1)+1 = (i+1)+1 at same
  rw [sub_add_cancel,add_assoc] at same
  have two : (0 : Site k) = 1+1 := add_left_cancel ((add_zero i).trans same)
  have val := congrArg Fin.val two
  simp [Fin.val_add,Nat.mod_eq_of_lt (by omega : 2 < k+5)] at val

theorem exists_chart {G K s r l} (g : C4C G) (clean : CleanBlockingCycle G K s r l) :
    ∃ k, Nonempty (CycleChart G K s k) := by
  let k := (r::l).length-5
  have big := clean.length
  have size : (r::l).length = k+5 := by omega
  let v := atSite (r::l) size
  have inj : Function.Injective v := by
    intro i j eq
    exact Fin.ext (clean.trace.distinct.getElem_inj_iff.1 eq)
  have listed : ∀ w, w ∈ K ↔ ∃ i, v i = w := by
    intro w
    rw [← clean.trace.mem,List.mem_iff_getElem]
    constructor
    · rintro ⟨i,hi,e⟩
      exact ⟨⟨i,by omega⟩,e⟩
    · rintro ⟨i,e⟩
      exact ⟨i.val,by omega,e⟩
  have inside (i : Site k) : v i ∈ K := (listed _).2 ⟨i,rfl⟩
  have along (i : Site k) : SArc G s (v i) (v (i+1)) := by
    have inf := (round_infix size).2 ⟨i,rfl,rfl⟩
    exact (List.isChain_cons_cons.1 (clean.directed.infix inf)).1
  have prev (i : Site k) : Nb G (v i) (v (i-1)) := by simpa using (along (i-1)).nb.symm
  choose out stars using fun i => exists_star₂ g.oriented
    (g.cubic (v i) (along i).nb.left_mem) (prev i) (along i).nb (inj.ne (distinct_sides i))
  have ext (i : Site k) : out i ∉ K := by
    intro old
    rcases (clean.induced _ (inside i) _ old).1 (stars i).nb₃ with adj | adj
    · obtain ⟨j,eq,other⟩ := (round_infix size).1 adj
      rw [inj eq] at other
      exact (stars i).bc other
    · obtain ⟨j,other,eq⟩ := (round_infix size).1 adj
      have near := inj eq
      have first : j = i-1 := eq_sub_of_add_eq near
      exact (stars i).ac (first ▸ other)
  exact ⟨k,⟨v,out,inj,listed,along,stars,ext,
    fun i => (clean.exterior _ (inside i) _ (ext i) (stars i).nb₃).1,
    fun i => (clean.exterior _ (inside i) _ (ext i) (stars i).nb₃).2⟩⟩

end Seven.CleanWindow
