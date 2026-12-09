module

public import Draft.Core.RunChoice

@[expose] public section

/-!
# The relative order of two disjoint surviving run arcs

For the full reduction, a pair with four distinct sites must lie on
opposite sides of the branch. For truncation, one run is the selected
run and the other starts at the truncated leaf.
-/

namespace Seven.RunIndex

variable {ι : Type*} (P : RunIndex ι)

inductive Selection where
  | full (valid : P.FullRuns)
  | left (anchor : ι) (valid : P.LeftTruncation anchor)
  | right (anchor : ι) (valid : P.RightTruncation anchor)

def Selection.marked {P : RunIndex ι} (sel : P.Selection) (i : ι) : Prop :=
  i ∈ P.runs ∧ match sel with
  | .full _ => True
  | .left e _ => i = e ∨ P.hi i < P.lo e
  | .right e _ => i = e ∨ P.hi e < P.lo i

def DisjointEnds (i j : ι) :=
  P.lo i ≠ P.lo j ∧ P.lo i ≠ P.hi j ∧ P.hi i ≠ P.lo j ∧ P.hi i ≠ P.hi j

/-- The two intervals are strictly separated, and one of their outside ends is a leaf. -/
def Across (i j : ι) := P.hi i < P.lo j ∧ (P.lo i = 0 ∨ P.hi j = P.length)

theorem Selection.order {P : RunIndex ι} {i j : ι} (S : P.Selection)
    (hi : S.marked i) (hj : S.marked j) (dis : P.DisjointEnds i j) : P.Across i j ∨ P.Across j i := by
  obtain ⟨mi,wi⟩ := hi
  obtain ⟨mj,wj⟩ := hj
  obtain ⟨loLo,loHi,hiLo,hiHi⟩ := dis
  cases S with
  | full full =>
    cases branch : P.branch with
    | none =>
      have a := (full.1 branch i mi).1
      have b := (full.1 branch j mj).1
      exact False.elim (loLo (a.trans b.symm))
    | some b =>
      have iOptions := full.2 b branch i mi
      have jOptions := full.2 b branch j mj
      unfold Across
      rcases iOptions with h | h | h <;> rcases jOptions with t | t | t <;> omega
  | left e h =>
    change i = e ∨ P.hi i < P.lo e at wi
    change j = e ∨ P.hi j < P.lo e at wj
    rcases wi with rfl | a <;> rcases wj with b | b
    · exact False.elim (loLo (congrArg P.lo b.symm))
    · exact Or.inr ⟨b,Or.inl (h.before_start j mj b)⟩
    · exact Or.inl ⟨b.symm ▸ a,Or.inl (h.before_start i mi a)⟩
    · exact False.elim (loLo ((h.before_start i mi a).trans (h.before_start j mj b).symm))
  | right e h =>
    change i = e ∨ P.hi e < P.lo i at wi
    change j = e ∨ P.hi e < P.lo j at wj
    rcases wi with rfl | a <;> rcases wj with b | b
    · exact False.elim (loLo (congrArg P.lo b.symm))
    · exact Or.inl ⟨b,Or.inr (h.suffix j mj b)⟩
    · exact Or.inr ⟨b.symm ▸ a,Or.inr (h.suffix i mi a)⟩
    · exact False.elim (hiHi ((h.suffix i mi a).trans (h.suffix j mj b).symm))

end Seven.RunIndex
