module

public import Draft.Core.BoundedCuts0
public import Draft.Core.BoundedCuts1
public import Draft.Core.BoundedCuts2
public import Draft.Core.BoundedCuts3

@[expose] public section

/-! Every retained cubic model passes the eligible centre and disjoint-arc cuts. -/

namespace Seven.Bounded

private theorem all_models : models=(full0++full1)++full2++full3 := by decide +kernel

private theorem verified {m : ℕ} (mem : m ∈ models) : plain m=true := by
  simp only [all_models,List.mem_append,or_assoc] at mem
  rcases mem with h | h | h | h
  · exact List.all_eq_true.1 full0_checked m h
  · exact List.all_eq_true.1 full1_checked m h
  · exact List.all_eq_true.1 full2_checked m h
  · exact List.all_eq_true.1 full3_checked m h

theorem checkedModels {m : Nat} (hm : m ∈ models) : plain m=true := verified hm

end Seven.Bounded
