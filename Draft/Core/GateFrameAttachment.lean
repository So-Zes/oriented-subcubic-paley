module

public import Draft.Core.GatePrintedStencil
public import Draft.Core.GateStarReversal
public import Draft.Core.GateStrategies

@[expose] public section

/-! # Applying a checked six-vertex receipt to its actual numbered stencil -/

namespace Seven.GateSheet

open GateTable GateCore

def Triple.actual (s : Triple) : GateStar.Ports := ⟨s.a,s.b,s.c⟩

def Face.actual (g : Face) : GateStar.Face := ⟨g.shape,g.slots.actual,g.center⟩

def Frame.actual (f : Frame) : GateStar.Frame := ⟨f.hubs.actual,f.first.actual,f.second.actual,f.last.actual⟩

private theorem arc (t p u v : ℕ) : RefereeRows.rule (arcRule t p u v)=GateStar.rule t p u v := by
  unfold arcRule GateStar.rule
  generalize t%3 = n
  cases n with
  | zero => rfl
  | succ n => cases n <;> rfl

private theorem face (g : Face) (h : Triple) : (g.rules h).map RefereeRows.rule=g.actual.rules h.actual := by
  simp only [Face.rules,GateStar.Face.rules,List.map_cons,List.map_nil,arc,Face.actual,Triple.actual]

private theorem listed (f : Frame) : f.rules.map RefereeRows.rule=f.actual.rules := by
  simp only [Frame.rules,List.map_append,face,Frame.actual,GateStar.Frame.rules]

theorem turned_rule (r : GateMirror.Rule) : RefereeRows.rule (turned r)=(RefereeRows.rule r).turned := by
  cases r with
  | direct => rfl
  | port k _ _ _ => cases k <;> rfl

private theorem distinct (f : Frame) (ok : f.sites.Nodup) : Function.Injective f.actual.vertex := by
  apply List.nodup_ofFn.1
  exact ok

/-- This reader applies to either orientation of every biclique receipt.
Only the proof of the rectangular colouring and the small directed-rule
trace vary between numerical placements. -/
theorem Covered.named {j : Tag} {w : ℕ} (receipt : Covered GateBits.models[j.val]! w) : (packedStencil j w).NamedBank := by
  obtain ⟨r,rfl,checked,labelled⟩ := receipt
  obtain ⟨apart,align⟩ := Bool.and_eq_true_iff.1 checked
  have one := distinct r.frame (of_decide_eq_true apart)
  have inside (e : GateMirror.Rule) (mem : e ∈ (stencil GateBits.models[j.val]! r.word).rules) :
      RefereeRows.rule (orient r.rev e) ∈ r.frame.actual.rules := by
    rw [←listed]
    exact List.mem_map_of_mem (f:=RefereeRows.rule) (of_decide_eq_true (List.all_eq_true.1 align e mem))
  apply Stencil.NamedBank.empty
  cases back : r.rev with
  | false =>
    apply r.frame.actual.of_labels _ labelled one
    intro q member
    rw [packed_rules] at member
    obtain ⟨e,he,rfl⟩ := List.mem_map.1 member
    simpa only [orient,back,Bool.false_eq_true,ite_false] using inside e he
  | true =>
    apply r.frame.actual.of_reversed_labels _ labelled one _ (packedStencil j r.word).tagged
    intro q member
    rw [packed_rules] at member
    obtain ⟨e,he,rfl⟩ := List.mem_map.1 member
    simpa only [orient,back,ite_true,turned_rule] using inside e he

end Seven.GateSheet
