module

public import Draft.Core.ThroughPatternNumeric
public import Draft.Core.ThroughContactMask
public import Draft.Core.ThroughPortList

@[expose] public section

/-! # Excluding every physical port order by a cover of required contacts -/

namespace Seven.Through.Frame.Pattern
open PairTable TwoSites


def fixedMask (l ms : List Edge) : Nat :=
  pack (base l ms) ||| pack (inner.map (Prod.map patchVertex patchVertex))


private theorem covered_iff {rules : List Rule} {keys : Nat → Nat} {count fixed top i : Nat}
    {xs : List Nat} {t : Chart} :
    (cover rules keys count fixed top xs t).testBit i = true ↔
      ∃ r ∈ rules, (r.area keys count fixed top xs t).testBit i = true := by
  induction rules with
  | nil => simp [cover]
  | cons r rs ih =>
    change ((cover rs keys count fixed top xs t) ||| r.area keys count fixed top xs t).testBit i = true ↔ _
    simp [Nat.testBit_or, Bool.or_eq_true, ih, or_comm]

/-- Every injective exterior has a catalogue witness whose edges are all present. -/
def Detects (keys : Nat → Nat) (count : Nat) (l ms : List Edge) : Prop :=
  ∀ (ns : List Port), ns.Nodup → ns.length = (ends ms).length →
    ∃ k < count, keys k &&& pack (frame l ms ns) = keys k

theorem detects_of_cover {keys : Nat → Nat} {count : Nat} {l ms : List Edge} {rules : List Rule}
    {t : Chart} (columns : t.Agrees (portCodes (ends ms).length))
    (covered : let top := 2 ^ (portCodes (ends ms).length).length - 1
               cover rules keys count (fixedMask l ms) top ((ends ms).map Fin.val) t = top) :
    Detects keys count l ms := by
  intro ns nd length
  let codes := portCodes (ends ms).length
  let top := 2^codes.length-1
  let xs := (ends ms).map Fin.val
  let fixed := fixedMask l ms
  have member : portCode ns ∈ codes := by
    change portCode ns ∈ portCodes (ends ms).length
    rw [portCodes_eq, ← length]
    exact List.mem_map_of_mem (mem_choices nd)
  obtain ⟨i, bound, hi⟩ := List.mem_iff_getElem.1 member
  have entry : codes[i]? = some (portCode ns) := (List.getElem?_eq_getElem bound).trans (congrArg some hi)
  have all : (cover rules keys count fixed top xs t).testBit i = true := by
    rw [covered, Nat.testBit_two_pow_sub_one]
    exact decide_eq_true bound
  obtain ⟨r, _, seen⟩ := covered_iff.1 all
  obtain ⟨small, contains⟩ := r.mask_at columns entry seen
  refine ⟨r.key, small, ?_⟩
  have real : pack (frame l ms ns) = fixed ||| contactBits xs (portCode ns) := by
    rw [frame_pack, contactBits_eq _ _ length.symm]
    rfl
  rwa [real]

theorem Detects.conflict {keys count l ms} (detects : Detects keys count l ms)
    (sound : ∀ j < count, ∃ w : Witness, w.fits (keys j) = true) {ns : List Port}
    (nd : ns.Nodup) (length : ns.length = (ends ms).length) :
    ¬ Girth5 (frame l ms ns).toFinset ∨ ¬ NoSharedPentagon (frame l ms ns).toFinset := by
  obtain ⟨k, bound, sub⟩ := detects ns nd length
  obtain ⟨w, good⟩ := sound k bound
  exact conflict_of_required_mask w good sub

end Seven.Through.Frame.Pattern
