module

public import Draft.Core.GateStarFrame
public import Draft.Core.GateCoverReverse

@[expose] public section

/-! # Reusing a biclique row after reversing all its arcs -/

namespace Seven.GateTable

theorem Rule.turned_twice (r : Rule) : r.turned.turned=r := by
  cases r with
  | direct => rfl
  | port k x y j => cases k <;> rfl

theorem Rule.turned_tag (ks : List Kind) (r : Rule) : r.turned.tagged ks=r.tagged ks := by
  cases r with
  | direct => rfl
  | port k x y j => cases k <;> rfl

end Seven.GateTable

namespace Seven.GateStar

open GateTable

/-- Reversing all the printed arcs swaps the two exterior colours of every
run. Translating the resulting input to put its first colour at zero lets
the same rectangular cover serve either orientation. -/
theorem Frame.of_reversed_labels {F : Frame} {rs : List Rule} (ks : List Kind)
    (labelsFor : AllLabels F.first.shape F.second.shape F.last.shape) (distinct : Function.Injective F.vertex)
    (listed : ∀ r ∈ rs, r.turned ∈ F.rules) (tags : rs.all (Rule.tagged ks)=true) :
    Covers ks rs [] := by
  have covered : Covers ks (rs.map Rule.turned) [] := by
    apply F.of_labels ks labelsFor distinct
    intro rule mem
    obtain ⟨r,hr,rfl⟩ := List.mem_map.1 mem
    exact listed r hr
  intro O _ _
  let E := O.turned ks
  let z := E.first 0
  obtain ⟨f,fit⟩ := covered (shifted E z) (by simp [shifted,z]) (by simp)
  refine ⟨fun i => -(f i+z),?_⟩
  intro r hr
  have member := List.mem_map_of_mem (f:=Rule.turned) hr
  have shiftedFit : r.turned.Fits (fun i => f i+z) E := shift_fit (fit _ member)
  have tagged := (r.turned_tag ks).trans (List.all_eq_true.1 tags r hr)
  simpa only [Rule.turned_twice] using (Rule.turned_fit (O:=O) tagged shiftedFit)

end Seven.GateStar
