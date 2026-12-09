module

public import Draft.Core.SlicedMeeting

@[expose] public section

/-!
# Checks on finite catalogues of boundary relations

The numeric checks are split into blocks. Concatenating blocks preserves
the lower bound on every word and the intersection condition against
the opposite catalogue.
-/

namespace Seven.EndGate.Bank
open SlicedCounts

def Good (n lo : ℕ) (a : Array ℕ) : Prop :=
  ∀ w ∈ a.toList, lo ≤ wordSize n w ∧ w<2^n

def Meet (r j : Array ℕ) : Prop :=
  ∀ w ∈ r.toList, ∀ u ∈ j.toList, w &&& u ≠ 0

def checkGood (n lo : ℕ) (a : Array ℕ) : Bool :=
  a.toList.all fun w => decide (lo ≤ wordSize n w ∧ w < 2^n)

def checkMeet (a b : Array ℕ) : Bool :=
  a.toList.all fun x => b.toList.all fun y => (x &&& y) != 0

theorem good_of_check {n lo : ℕ} {a : Array ℕ} (h : checkGood n lo a = true) : Good n lo a := by
  intro w hw
  exact of_decide_eq_true ((List.all_eq_true.1 h) w hw)

theorem meet_of_check {r j : Array ℕ} (h : checkMeet r j = true) : Meet r j := by
  intro w hw u hu
  exact bne_iff_ne.1 (List.all_eq_true.1 (List.all_eq_true.1 h w hw) u hu)

theorem Good.add {n lo : ℕ} {a b : Array ℕ} (ha : Good n lo a) (hb : Good n lo b) : Good n lo (a++b) := by
  intro w hw
  rw [Array.toList_append,List.mem_append] at hw
  exact hw.elim (ha w) (hb w)

theorem Meet.add {r a b : Array ℕ} (ha : Meet r a) (hb : Meet r b) : Meet r (a++b) := by
  intro w hw u hu
  rw [Array.toList_append,List.mem_append] at hu
  exact hu.elim (ha w hw u) (hb w hw u)

theorem combined {n rlo jlo : ℕ} {r j : Array ℕ}
    (hr : Good n rlo r) (hj : Good n jlo j) (hm : Meet r j) :
    Intersects n rlo jlo r.toList j.toList :=
  ⟨fun w hw => (hr w hw).1,fun w hw => (hj w hw).1,fun w hw => (hr w hw).2,hm⟩

def select (bank : Array ℕ) (indices : List ℕ) : List ℕ := indices.filterMap fun i => bank[i]?

theorem select_mem {bank : Array ℕ} {indices : List ℕ} {w : ℕ} (h : w ∈ select bank indices) :
    w ∈ bank.toList := by
  obtain ⟨i,_,hit⟩ := List.mem_filterMap.1 h
  exact List.mem_of_getElem? (by simpa only [Array.getElem?_toList] using hit : bank.toList[i]? = some w)

end Seven.EndGate.Bank
