module

public import Draft.Core.GateClassQueries

@[expose] public section

/-! # Testing port-name compatibility and exterior requests against all exceptional words at once -/

namespace Seven.GateTable.ClassMasks

open NamedQuery

abbrev Views := Array (Array (ℕ × ℕ))

/-- One bit per boundary word, with the first word in the least significant position. -/
def flags (ws : List ℕ) (f : ℕ → Bool) : ℕ := (BitVec.ofBoolListLE (ws.map f)).toNat

theorem flags_at {ws : List ℕ} (f : ℕ → Bool) (j : Fin ws.length) :
    (flags ws f).testBit j.val=f ws[j.val] := by
  rw [flags,BitVec.testBit_toNat,BitVec.getLsbD_ofBoolListLE,
    List.getD_eq_getElem _ _ (by simp),List.getElem_map]

/-- The two columns of an ordered pair test equal colours and a Paley arc. -/
def columns (ks : List Kind) (ws : List ℕ) : Views :=
  Array.ofFn fun a : Slot ks => Array.ofFn fun b : Slot ks =>
    (flags ws fun w => decide (reading a w=reading b w),
     flags ws fun w => decide (Slice.Arc (reading a w) (reading b w)))

def lookup {ks : List Kind} (v : Views) (a b : Slot ks) : ℕ × ℕ := (v[a.val]!)[b.val]!

private theorem at_index {α : Type*} [Inhabited α] {n : ℕ} (f : Fin n → α) (i : Fin n) :
    (Array.ofFn f)[i.val]! = f i := by
  rw [getElem!_pos _ _ (by simp),Array.getElem_ofFn]

private theorem columns_at {ks : List Kind} (ws : List ℕ) (a b : Slot ks) :
    lookup (columns ks ws) a b =
      (flags ws fun w => decide (reading a w=reading b w),
       flags ws fun w => decide (Slice.Arc (reading a w) (reading b w))) := by
  simp only [lookup,columns,at_index]

private theorem column_equal {ks : List Kind} (ws : List ℕ) (a b : Slot ks) (j : Fin ws.length) :
    (lookup (columns ks ws) a b).1.testBit j.val=decide (reading a ws[j.val]=reading b ws[j.val]) := by
  rw [columns_at,flags_at]

private theorem column_arc {ks : List Kind} (ws : List ℕ) (a b : Slot ks) (j : Fin ws.length) :
    (lookup (columns ks ws) a b).2.testBit j.val=decide (Slice.Arc (reading a ws[j.val]) (reading b ws[j.val])) := by
  rw [columns_at,flags_at]

/-- Intersect the indicated columns starting with every index in the list. -/
def meet {α : Type*} (f : α → ℕ) (limit : ℕ) (xs : List α) : ℕ :=
  xs.foldr (fun x t => f x &&& t) (2^limit-1)

private theorem meet_at {α : Type*} {f : α → ℕ} {i limit : ℕ} (xs : List α) (room : i < limit)
    (each : ∀ x ∈ xs, (f x).testBit i=true) : (meet f limit xs).testBit i=true := by
  induction xs with
  | nil => exact (Nat.testBit_two_pow_sub_one ..).trans (decide_eq_true room)
  | cons x xs ih => exact (Nat.testBit_and ..).trans (Bool.and_eq_true_iff.2
      ⟨each x List.mem_cons_self,ih fun x hx => each x (List.mem_cons_of_mem _ hx)⟩)

def compatible {ks : List Kind} (v : Views) (limit : ℕ) (cls : Slot ks → Slot ks) : ℕ :=
  meet (fun a => (lookup v a (cls a)).1) limit (List.finRange (portList ks).length)

theorem compatible_at {ks : List Kind} {ws : List ℕ} {cls : Slot ks → Slot ks} (j : Fin ws.length)
    (fits : Compatible cls ws[j.val]) : (compatible (columns ks ws) ws.length cls).testBit j.val=true := by
  apply meet_at _ j.isLt
  intro a _
  rw [column_equal,decide_eq_true (fits a)]

def allowed {ks : List Kind} (v : Views) (limit : ℕ) (q : Query (Slot ks)) : ℕ :=
  meet (fun e => (lookup v e.1 e.2).2) limit q.arc.toList &&&
    meet (fun e => (2^limit-1) ^^^ (lookup v e.1 e.2).1) limit q.different

private theorem allowed_at {ks : List Kind} {ws : List ℕ} {q : Query (Slot ks)} (j : Fin ws.length)
    (fit : AtQuery q ws[j.val]) : (allowed (columns ks ws) ws.length q).testBit j.val=true := by
  rw [allowed,Nat.testBit_and,Bool.and_eq_true_iff]
  constructor
  · apply meet_at _ j.isLt
    intro e he
    rw [column_arc,decide_eq_true (fit.1 e (List.mem_toFinset.2 he))]
  · apply meet_at _ j.isLt
    intro e he
    rw [Nat.testBit_xor,column_equal,Nat.testBit_two_pow_sub_one,decide_eq_true j.isLt,
      decide_eq_false (fit.2 e (List.mem_toFinset.2 he))]
    rfl

/-- Zero intersection excludes an actual compatible exterior colouring of the request. -/
theorem clears_of_mask {ks : List Kind} {ws : List ℕ} {s : ℕ} {cls : Slot ks → Slot ks} {q : Query (Slot ks)}
    (empty : compatible (columns ks ws) ws.length cls &&& allowed (columns ks ws) ws.length q=0) :
    clears ks ws s cls q=true := by
  apply List.all_eq_true.2
  intro w hw
  by_cases fits : Compatible cls w
  · have avoid : ¬AtQuery q w := by
      intro accepts
      obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.1 hw
      let j : Fin ws.length := ⟨i,hi⟩
      have bit := congrArg (fun r : ℕ => r.testBit i) empty
      rw [Nat.testBit_and,compatible_at j fits,allowed_at j accepts] at bit
      simp at bit
    simp [avoid]
  · simp [fits]

end Seven.GateTable.ClassMasks
