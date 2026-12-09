module

public import Draft.Core.ThroughNumericData
public import Draft.Core.ThroughPatternChart4
public import Draft.Core.ThroughPatternChart6

@[expose] public section

/-! The numerical retained-edge and contact tests produce a witness on the actual graph. -/

namespace Seven.Through.Frame.Numeric

private theorem selections_eq {α β : Type} (n : Nat) (l : List α) (f : List α → β) (rest : List β) :
    selectionsAux n l f rest = List.sublistsLenAux n l f rest := by
  induction l generalizing n f rest with
  | nil => cases n <;> rfl
  | cons a l ih =>
    cases n with
    | zero => rfl
    | succ n => simp only [selectionsAux, List.sublistsLenAux, ih]

theorem rows_eq (l : List Edge) : rows l = Seven.Through.Frame.rows l := by
  simp only [rows, Seven.Through.Frame.rows, List.sublistsLen, selections_eq]

private theorem pack_eq (l : List Edge) :
    pack l = TwoSites.pack (l.map (Prod.map oldVertex oldVertex)) := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    exact congrArg (fun m => (2^(16*e.1.val+e.2.val)) ||| m) ih

theorem oldMask_eq (l ms : List Edge) : oldMask l ms = TwoSites.pack (base l ms) :=
  pack_eq _

theorem patch_eq : patchMask = TwoSites.pack (inner.map (Prod.map patchVertex patchVertex)) := by
  decide +kernel

theorem fixed_eq (l ms : List Edge) : oldMask l ms ||| patchMask = Pattern.fixedMask l ms := by
  simp only [Pattern.fixedMask, oldMask_eq, patch_eq]

set_option maxRecDepth 6000 in
private theorem from_chart {n count : Nat} {keys : Nat → Nat} {l ms : List Edge}
    {rules : List Pattern.Rule} {t : Pattern.Chart}
    (size : (ends ms).length = n) (columns : t.Agrees (portCodes n))
    (hit : let top := 2^(portCodes n).length-1
       Pattern.cover rules keys count (oldMask l ms ||| patchMask) top ((ends ms).map Fin.val) t = top) :
    Pattern.Detects keys count l ms := by
  have physicalSize : (Seven.Through.Frame.ends ms).length = n := size
  apply Pattern.detects_of_cover (rules := rules) (t := t)
  · simpa only [physicalSize] using columns
  · dsimp only
    rw [physicalSize, ← fixed_eq]
    exact hit

private theorem four_positions : (Seven.Through.Frame.portCodes 4).length = 360 := by decide +kernel
private theorem six_positions : (Seven.Through.Frame.portCodes 6).length = 720 := by decide +kernel

set_option exponentiation.threshold 1024 in
set_option maxRecDepth 6000 in
theorem contacts_detects (rules : List Pattern.Rule) {keys : Nat → Nat} {count : Nat} {l ms : List Edge}
    (distinct : (Seven.Through.Frame.ends ms).Nodup)
    (pass : (Certificate.contacts rules).check keys count l ms = true) : Pattern.Detects keys count l ms := by
  have endpoints : (ends ms).Nodup := distinct
  by_cases four : (ends ms).length = 4
  · apply from_chart (rules := rules) four Pattern.chart4_agrees
    apply beq_iff_eq.1
    simpa only [Certificate.check, ite_eq_left endpoints, ite_eq_left four, four_positions] using pass
  by_cases six : (ends ms).length = 6
  · apply from_chart (rules := rules) six Pattern.chart6_agrees
    apply beq_iff_eq.1
    simpa only [Certificate.check, ite_eq_left endpoints, ite_eq_right four, ite_eq_left six, six_positions] using pass
  simp only [Certificate.check, ite_eq_left endpoints, ite_eq_right four, ite_eq_right six, Bool.false_eq_true] at pass

set_option maxRecDepth 6000 in
theorem Certificate.sound (cert : Certificate) {keys : Nat → Nat} {count : Nat} {l ms : List Edge}
    {ns : List Port} (library : ∀ k < count, ∃ w : TwoSites.Witness, w.fits (keys k) = true)
    (distinct : (Seven.Through.Frame.ends ms).Nodup) (nd : ns.Nodup)
    (length : ns.length = (Seven.Through.Frame.ends ms).length)
    (pass : cert.check keys count l ms = true) :
    ¬ Girth5 (frame l ms ns).toFinset ∨ ¬ NoSharedPentagon (frame l ms ns).toFinset := by
  have endpoints : (ends ms).Nodup := distinct
  cases cert with
  | intact k =>
    simp only [Certificate.check, ite_eq_left endpoints, Bool.and_eq_true_iff, decide_eq_true_eq,
      beq_iff_eq] at pass
    obtain ⟨w, fits⟩ := library k pass.1
    have contained := pass.2
    rw [oldMask_eq] at contained
    rcases conflict_of_required_mask w fits contained with short | shared
    · exact Or.inl fun g => short (g.mono (base_subset l ms ns))
    · exact Or.inr fun sep => shared (sep.mono (base_subset l ms ns))
  | contacts rules =>
    exact (contacts_detects rules distinct pass).conflict library nd length

end Seven.Through.Frame.Numeric
