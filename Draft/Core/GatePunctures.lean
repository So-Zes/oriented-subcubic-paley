module

public import Draft.Core.GateBudgetData
public import Draft.Core.PaletteBridge

@[expose] public section

/-!
# Effective marked or paired arcs in the directed core numbering

An ordinary mark needs different colours at the punctured ends. A paired
move only needs a colouring after deletion. Each usable bit has a packed
witness for precisely that condition.
-/

namespace Seven.GateCore

open Finset PairTable

private def label (w : ℕ) (v : Fin 8) : Fin 7 := Fin.ofNat 7 ((w >>> (3*v.val)) &&& 7)

private def checkOne (j : Tag) (paired : Bool) (e : Edge) : Bool :=
  let f := label (punctureWord j paired e)
  !useful j paired e || ((paired || f e.1 != f e.2) && (arcs j).all fun k => k==e ||
    Slice.arcT.testBit (7*(f k.1).val+(f k.2).val))

set_option maxRecDepth 10000 in
private theorem checked_punctures : ∀ (j : Tag) (p : Bool), ((arcs j).all (checkOne j p))=true := by
  decide +kernel

/-- Positive entries suffice for the lower bound on effective elements in
an actual cluster. -/
theorem maskPuncture (j : Tag) (paired : Bool) (e : Edge) (he : e ∈ arcs j)
    (good : useful j paired e=true) :
    ∃ f : Fin 8 → Fin 7, QMap ((arcs j).toFinset.erase e) f ∧ (paired=false → f e.1≠f e.2) := by
  let f := label (punctureWord j paired e)
  have raw := List.all_eq_true.1 (checked_punctures j paired) e he
  change (!useful j paired e || ((paired || f e.1 != f e.2) && _))=true at raw
  rw [good,Bool.not_true,Bool.false_or,Bool.and_eq_true,Bool.or_eq_true] at raw
  refine ⟨f,?_,?_⟩
  · intro k hk
    obtain ⟨diff,mem⟩ := mem_erase.1 hk
    have hit := List.all_eq_true.1 raw.2 k (List.mem_toFinset.1 mem)
    apply (palette_arc_iff _ _).1
    simpa only [beq_eq_false_iff_ne.2 diff,Bool.false_or,Slice.Arc] using hit
  · intro ordinary
    exact bne_iff_ne.1 (raw.1.resolve_left (fun yes => Bool.false_ne_true (ordinary.symm.trans yes)))

end Seven.GateCore
