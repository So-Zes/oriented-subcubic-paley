module

public import Mathlib.Data.Fintype.Basic
public import Draft.Core.OneOpenSteps0
public import Draft.Core.OneOpenSteps1
public import Draft.Core.OneOpenSteps2
public import Draft.Core.OneOpenSteps3
public import Draft.Core.OneOpenSteps4
public import Draft.Core.OneOpenSteps5
public import Draft.Core.OneOpenSteps6
public import Draft.Core.OneOpenSteps7

@[expose] public section

/-!
# The one-open-arm family is closed under all legal letters

The indices refer to actual rotations of every canonical appendix state.
A witness therefore compares the three physical arm colours position by
position without a further choice of multiplier.
-/

namespace Seven.OneOpen

open CleanWindow

private theorem indexed (i : Index) (l : Letter) : ∃ j : Index, works i j l = true := by
  let r : Fin 100 := ⟨i.val % 100,Nat.mod_lt _ (by decide)⟩
  let b : Fin 8 := ⟨i.val / 100,by omega⟩
  have same : blockIndex b.val r = i := by
    apply Fin.ext
    change (100*(i.val/100)+i.val%100)%791 = i.val
    omega
  suffices branch : ∀ k : Fin 8, ∃ j : Index, works (blockIndex k.val r) j l = true by
    simpa only [same] using branch b
  intro k
  fin_cases k
  exacts [⟨_,steps0 r l⟩,⟨_,steps1 r l⟩,⟨_,steps2 r l⟩,⟨_,steps3 r l⟩,
    ⟨_,steps4 r l⟩,⟨_,steps5 r l⟩,⟨_,steps6 r l⟩,⟨_,steps7 r l⟩]

theorem step_witness (i : Index) (l : Letter) (allowed : previous (record i) = false ∨ pinned l = false) :
    ∃ j, check (record j) (!(side (record i))) (pinned l) (nextRows (record i) l) = true := by
  obtain ⟨j,ok⟩ := indexed i l
  refine ⟨j,?_⟩
  rcases allowed with prev | mark
  · simpa [works,prev] using ok
  · simpa [works,mark] using ok

set_option maxHeartbeats 0 in
/-- The end of a run still has at least three possible site colours. -/
theorem run_ends : ∀ (i : Index) (r : Colour), bit (neighbourhood false 0) r = true →
    large (collected (record i) (closing r)) = true := by decide +kernel

set_option maxHeartbeats 0 in
/-- The same three choices survive at the far end of a shared arm. -/
theorem shared_ends : ∀ (i : Index), side (record i) = false →
    large (collected (record i) (fun j => neighbourhood true (arm j))) = true := by decide +kernel

end Seven.OneOpen
