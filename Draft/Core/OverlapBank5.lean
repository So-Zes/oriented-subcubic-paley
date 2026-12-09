module

public import Draft.Core.OverlapCodes5
public import Draft.Core.OverlapPlans5_0
public import Draft.Core.OverlapPlans5_1
public import Draft.Core.OverlapPlans5_2
public import Draft.Core.OverlapPlans5_3

@[expose] public section

/-! Select the checked strategy for the two limb orientations. -/

namespace Seven.PentagonUnion.Overlap.Slots5

def strategies : Array (Checked layout palette) := #[
    strategy0,strategy1,strategy2,strategy3,strategy4,strategy5,strategy6,strategy7,
    strategy8,strategy9,strategy10,strategy11,strategy12,strategy13,strategy14,strategy15,
    strategy16,strategy17,strategy18,strategy19,strategy20,strategy21,strategy22,strategy23,
    strategy24,strategy25,strategy26,strategy27,strategy28,strategy29,strategy30,strategy31,
    strategy32,strategy33,strategy34,strategy35,strategy36,strategy37,strategy38,strategy39,
    strategy40,strategy41,strategy42,strategy43,strategy44,strategy45,strategy46,strategy47,
    strategy48,strategy49,strategy50,strategy51,strategy52,strategy53,strategy54]

def chosen (s t : Fin 128) : Checked layout palette :=
  strategies[advice s t]?.getD strategy0

set_option maxRecDepth 12000 in
private theorem all_words : strategies.map (fun g => g.allowed) = codes := by
  apply Array.ext'
  rw [Array.toList_map]
  rfl

theorem chosen_word (s t : Fin 128) : (chosen s t).allowed = word s t := by
  unfold chosen word
  rw [← all_words,Array.getElem?_map]
  cases strategies[advice s t]? <;> rfl

end Seven.PentagonUnion.Overlap.Slots5
