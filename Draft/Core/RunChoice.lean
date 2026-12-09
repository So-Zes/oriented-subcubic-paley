module

public import Draft.Core.ClusterReduction

@[expose] public section

/-!
# Choosing the reduction of a path in section 11

The run is identified by its physical name. Different runs may have both
end positions in common. Choose the earliest finishing eligible run from
the first leaf, or make the reverse choice from the other leaf.
-/

namespace Seven

/-- Ordered endpoints of the runs on a leaf-to-leaf path, possibly through
a branch vertex. The branch itself has no arm. -/
structure RunIndex (ι : Type*) where
  runs : Finset ι
  lo : ι → ℕ
  hi : ι → ℕ
  length : ℕ
  branch : Option ℕ
  ordered : ∀ i ∈ runs, lo i < hi i
  bound : ∀ i ∈ runs, hi i ≤ length
  away : ∀ b, branch = some b → ∀ i ∈ runs, lo i ≠ b ∧ hi i ≠ b

namespace RunIndex

variable {ι : Type*} (P : RunIndex ι)

def EligibleLeft (i : ι) : Prop := 0 < P.lo i ∧ ∀ b, P.branch = some b → P.lo i < b

def EligibleRight (i : ι) : Prop := P.hi i < P.length ∧ ∀ b, P.branch = some b → b < P.hi i

/-- All earlier runs wholly within the deleted prefix start at its leaf. -/
structure LeftTruncation (i : ι) : Prop where
  member : i ∈ P.runs
  eligible : P.EligibleLeft i
  earliest : ∀ j ∈ P.runs, P.EligibleLeft j → P.hi i ≤ P.hi j
  before_start : ∀ j ∈ P.runs, P.hi j < P.lo i → P.lo j = 0

/-- After reversing the order, all runs wholly within the deleted prefix
again start at its leaf. -/
structure RightTruncation (i : ι) : Prop where
  member : i ∈ P.runs
  eligible : P.EligibleRight i
  latest : ∀ j ∈ P.runs, P.EligibleRight j → P.lo j ≤ P.lo i
  suffix : ∀ j ∈ P.runs, P.hi i < P.lo j → P.hi j = P.length

/-- The complete-path alternatives if neither truncation is required. -/
def FullRuns : Prop :=
  (P.branch = none → ∀ i ∈ P.runs, P.lo i = 0 ∧ P.hi i = P.length) ∧
  ∀ b, P.branch = some b → ∀ i ∈ P.runs,
    (P.lo i = 0 ∧ P.hi i < b) ∨ (b < P.lo i ∧ P.hi i = P.length) ∨
      (P.lo i = 0 ∧ P.hi i = P.length)

private theorem choose_left (found : ∃ i ∈ P.runs, P.EligibleLeft i) : ∃ i, P.LeftTruncation i := by
  classical
  let finish (k : ℕ) := ∃ i ∈ P.runs, P.EligibleLeft i ∧ P.hi i = k
  have ex : ∃ k, finish k := by
    obtain ⟨i, hi, eligible⟩ := found
    exact ⟨_, i, hi, eligible, rfl⟩
  obtain ⟨i, hi, eligible, e⟩ := Nat.find_spec ex
  have first (j) (hj : j ∈ P.runs) (ok : P.EligibleLeft j) : P.hi i ≤ P.hi j := by
    rw [e]
    exact Nat.find_min' ex ⟨j,hj,ok,rfl⟩
  refine ⟨i, hi, eligible, first, ?_⟩
  intro j hj before
  by_contra ne
  have ij := P.ordered i hi
  have jj := P.ordered j hj
  have other : P.EligibleLeft j :=
    ⟨by omega, fun b hb => jj.trans (before.trans (eligible.2 b hb))⟩
  have := first j hj other
  omega

private theorem choose_right (found : ∃ i ∈ P.runs, P.EligibleRight i) : ∃ i, P.RightTruncation i := by
  classical
  let back (k : ℕ) := ∃ i ∈ P.runs, P.EligibleRight i ∧ P.length - P.lo i = k
  have ex : ∃ k, back k := by
    obtain ⟨i, hi, eligible⟩ := found
    exact ⟨_, i, hi, eligible, rfl⟩
  obtain ⟨i, hi, eligible, e⟩ := Nat.find_spec ex
  have last (j) (hj : j ∈ P.runs) (ok : P.EligibleRight j) : P.lo j ≤ P.lo i := by
    have h := Nat.find_min' ex ⟨j,hj,ok,rfl⟩
    have ii := (P.ordered i hi).le.trans (P.bound i hi)
    have jj := (P.ordered j hj).le.trans (P.bound j hj)
    omega
  refine ⟨i, hi, eligible, last, ?_⟩
  intro j hj after
  by_contra ne
  have ij := P.ordered i hi
  have jj := P.ordered j hj
  have limit := P.bound j hj
  have other : P.EligibleRight j :=
    ⟨by omega, fun b hb => (eligible.2 b hb).trans (after.trans jj)⟩
  have := last j hj other
  omega

/-- The choice in §11 and the classification of all remaining runs. -/
theorem choose : (∃ i, P.LeftTruncation i) ∨ (∃ i, P.RightTruncation i) ∨ P.FullRuns := by
  classical
  by_cases left : ∃ i ∈ P.runs, P.EligibleLeft i
  · exact Or.inl (P.choose_left left)
  by_cases right : ∃ i ∈ P.runs, P.EligibleRight i
  · exact Or.inr (Or.inl (P.choose_right right))
  right
  right
  constructor
  · intro full i hi
    have endBound := P.bound i hi
    constructor
    · by_contra ne
      exact left ⟨i, hi, ⟨by omega, fun _ hb => by simp [full] at hb⟩⟩
    · by_contra ne
      exact right ⟨i, hi, ⟨by omega, fun _ hb => by simp [full] at hb⟩⟩
  · intro b branch i hi
    obtain ⟨lo,up⟩ := P.away b branch i hi
    have bound := P.bound i hi
    have order := P.ordered i hi
    have leftSide : P.lo i < b → P.lo i = 0 := by
      intro before
      by_contra ne
      exact left ⟨i,hi,⟨by omega, fun b' h => (Option.some.inj (branch.symm.trans h) ▸ before)⟩⟩
    have rightSide : b < P.hi i → P.hi i = P.length := by
      intro after
      by_contra ne
      exact right ⟨i,hi,⟨by omega, fun b' h => (Option.some.inj (branch.symm.trans h) ▸ after)⟩⟩
    by_cases early : P.hi i < b
    · exact Or.inl ⟨leftSide (order.trans early),early⟩
    by_cases late : b < P.lo i
    · exact Or.inr (Or.inl ⟨late,rightSide (late.trans order)⟩)
    exact Or.inr (Or.inr ⟨leftSide (by omega),rightSide (by omega)⟩)

end RunIndex
end Seven
