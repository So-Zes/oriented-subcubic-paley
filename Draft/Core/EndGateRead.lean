module

public import Draft.Core.EndGateColumns
public import Draft.Core.EndGateExhaust
public import Draft.Core.EndGateProtocol

@[expose] public section

/-!
# Reading the row of an actual tight end

The six physical widths determine a diagram in the finite catalogue.
This identifies the count verified for each of the ordinary pair
views and for the nine necklace views.
-/

namespace Seven.EndGate
open Compute

private theorem found (k : Kind) (back : Bool) (e : Fin 6 → Elem) (tight : Tight k (fun i => (e i).cost)) :
    ∃ i : Fin 112, (diagram i).long=(k == .beta) ∧ (diagram i).back=back ∧
      unpack (diagram i).code=(fun j => (e j).cost) := by
  apply covers
  cases k <;> simpa [IsTight,Tight] using tight

theorem pair_read (rows : Rows) (k : Kind) (back : Bool) (e : Fin 6 → Elem)
    (tight : Tight k (fun i => (e i).cost)) (p : Option Bool) :
    Diagonal.check (k == .beta) back p (fun i => (e i).cost) = true := by
  obtain ⟨i,hl,hb,hc⟩ := found k back e tight
  obtain ⟨_,pa,_,_⟩ := pair_views p
  have lg : (pairView p).val<3 := by
    cases p with
    | none => decide
    | some b => cases b <;> decide
  simpa only [Certificate,verifyView,ite_eq_left lg,hl,hb,hc,pa] using rows i (pairView p)

private theorem profile_read (rows : Rows) (back : Bool) (e : Fin 6 → Elem)
    (tight : Tight .beta (fun i => (e i).cost)) (view : Fin 12) (triple : ¬view.val<3) :
    Profile.check (modeOf view) back (passOf view) (fun i => (e i).cost) = true := by
  obtain ⟨i,hl,hb,hc⟩ := found .beta back e tight
  change (diagram i).long=true at hl
  simpa only [Certificate,verifyView,ite_eq_right triple,hl,ite_true,hb,hc] using rows i view

theorem triple_read (rows : Rows) (back : Bool) (e : Fin 6 → Elem)
    (tight : Tight .beta (fun i => (e i).cost)) :
    Profile.check .triple back none (fun i => (e i).cost) = true :=
  profile_read rows back e tight 3 (by decide)

theorem sew_read (rows : Rows) (back : Bool) (e : Fin 6 → Elem)
    (tight : Tight .beta (fun i => (e i).cost)) (mark forward dir : Bool) :
    Profile.check (.sew mark forward) back (some dir) (fun i => (e i).cost) = true := by
  obtain ⟨mo,pa,_,_⟩ := sew_views mark forward dir
  have hi : ¬(sewView mark forward dir).val<3 := by unfold sewView; dsimp; omega
  simpa only [mo,pa] using profile_read rows back e tight (sewView mark forward dir) hi

end Seven.EndGate
