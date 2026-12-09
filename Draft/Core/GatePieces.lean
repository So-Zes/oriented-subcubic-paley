module

public import Draft.Core.PinPullback

@[expose] public section

/-!
# Local relations of the cluster gates

The central labels and the possibly repeated exterior labels are shared.
Only the arm of a mark or the two arms of a run get new labels. Their
directions are the actual incidences of the patch in §14.
-/

namespace Seven

open Finset

inductive GatePiece where
  | direct (u v : ℕ)
  | tip (z w : ℕ) (toward : Bool)
  | mark (q a r w : ℕ) (toward : Bool)
  | run (q a b r u v : ℕ)
deriving DecidableEq

namespace GatePiece

def inner : GatePiece → Finset ℕ
  | .direct .. | .tip .. => ∅
  | .mark _ a _ _ _ => {a}
  | .run _ a b _ _ _ => {a,b}

def arcs : GatePiece → ArcPin.ArcSet
  | .direct u v => {(u,v)}
  | .tip z w s => {ArcPin.leg z w s}
  | .mark q a r w s => {(q,a),(a,r),ArcPin.leg a w s}
  | .run q a b r u v => {(q,a),(a,b),(b,r),(a,u),(v,b)}

/-- Only private arm names must differ from all their boundary names. -/
def Placed : GatePiece → Prop
  | .direct .. | .tip .. => True
  | .mark q a r w _ => q ≠ a ∧ r ≠ a ∧ w ≠ a
  | .run q a b r u v => a ≠ b ∧ q ≠ a ∧ q ≠ b ∧ r ≠ a ∧ r ≠ b ∧
    u ≠ a ∧ u ≠ b ∧ v ≠ a ∧ v ≠ b

/-- The finite gate table sees one such relation for each original edge,
marked arc, run arc or degree-two boundary contact of the cluster. -/
def Fits (f : ℕ → Fin 7) : GatePiece → Prop
  | .direct u v => paley (f u) (f v)
  | .tip z w s => incident s (f z) (f w)
  | .mark q _ r w s => ∃ c, paley (f q) c ∧ paley c (f r) ∧ incident s c (f w)
  | .run q _ _ r u v => ∃ c d, paley (f q) c ∧ paley c d ∧ paley d (f r) ∧
    paley c (f u) ∧ paley (f v) d

private theorem leg_iff {u v : ℕ} {s : Bool} {f : ℕ → Fin 7} :
    QMap {ArcPin.leg u v s} f ↔ incident s (f u) (f v) := by
  cases s <;> simp [ArcPin.leg]

/-- Recover the actual arc map from the finite relation while retaining
every label outside this piece's private arms. -/
theorem realize (p : GatePiece) (place : p.Placed) {f : ℕ → Fin 7} (fit : p.Fits f) :
    ∃ g, QMap p.arcs g ∧ ∀ v, v ∉ p.inner → g v = f v := by
  cases p with
  | direct u v => exact ⟨f, qmap_singleton.2 fit, fun _ _ => rfl⟩
  | tip z w s => exact ⟨f, leg_iff.2 fit, fun _ _ => rfl⟩
  | mark q a r w s =>
    obtain ⟨qa,ra,wa⟩ := place
    obtain ⟨c,hq,hr,hw⟩ := fit
    let g := Function.update f a c
    have old (v) (h : v ≠ a) : g v = f v := Function.update_of_ne h _ _
    have atArm : g a = c := Function.update_self ..
    refine ⟨g, ?_, fun v hv => old v (fun eq => hv (mem_singleton.2 eq))⟩
    change QMap (insert (q,a) (insert (a,r) {ArcPin.leg a w s})) g
    rw [qmap_insert, qmap_insert, leg_iff, atArm, old q qa, old r ra, old w wa]
    exact ⟨hq, hr, hw⟩
  | run q a b r u v =>
    obtain ⟨ab,qa,qb,ra,rb,ua,ub,va,vb⟩ := place
    obtain ⟨c,d,hq,mid,hr,hu,hv⟩ := fit
    let g := Function.update (Function.update f a c) b d
    have old (w) (wa : w ≠ a) (wb : w ≠ b) : g w = f w := by simp [g, wb, wa]
    have atA : g a = c := by simp [g, ab]
    have atB : g b = d := Function.update_self ..
    refine ⟨g, ?_, ?_⟩
    · simp only [arcs, qmap_insert, qmap_singleton]
      rw [atA, atB, old q qa qb, old r ra rb, old u ua ub, old v va vb]
      exact ⟨hq,mid,hr,hu,hv⟩
    · intro w outside
      exact old w (fun eq => outside (mem_insert.2 (Or.inl eq)))
        (fun eq => outside (mem_insert_of_mem (mem_singleton.2 eq)))

end GatePiece
end Seven
