module

public import Draft.Core.PathStateMasks

@[expose] public section

/-!
# The closed family of alternating-path states

The 278 representatives in the appendix are stored with every distinct
dilation. Each of the 147 base cases and 5,586 successor cases refers to a
chosen member whose seven rows are contained in the available colours.
-/

namespace Seven.AlternatingPath

open CleanWindow

private theorem starts : ∀ k a b, checkBase k a b = true := by
  intro k
  cases k <;> decide +kernel

set_option maxRecDepth 100000 in
private theorem source_l : ∀ (i : Record .source) t, checkNext .source false i t = true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem source_r : ∀ (i : Record .source) t, checkNext .source true i t = true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem sink_l : ∀ (i : Record .sink) t, checkNext .sink false i t = true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem sink_r : ∀ (i : Record .sink) t, checkNext .sink true i t = true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem mixed_l : ∀ (i : Record .mixed) t, checkNext .mixed false i t = true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem mixed_r : ∀ (i : Record .mixed) t, checkNext .mixed true i t = true := by decide +kernel

private theorem successors (k : Kind) (out : Bool) : ∀ i t, checkNext k out i t = true := by
  cases k <;> cases out
  · exact source_l
  · exact source_r
  · exact sink_l
  · exact sink_r
  · exact mixed_l
  · exact mixed_r

/-- Existentially realisable endpoint relation of a path with a given list
of further exterior colours, normalized at the start. -/
inductive Realised (k : Kind) : Bool → Colour → (Colour → Colour → Prop) → Prop where
  | base (a b : Colour) : Realised k k.pathOut b (Snoc (!k.pathOut) b (Snoc k.pathOut a (Start k)))
  | snoc {out t R} (old : Realised k out t R) (port : Colour) :
      Realised k (!out) port (Snoc out port R)

/-- Every path with at least two edges contains one complete representative
with its actual endpoint type and final port colour. -/
theorem Realised.cover {k : Kind} {out : Bool} {t : Colour} {R : Colour → Colour → Prop}
    (path : Realised k out t R) :
    ∃ i : Record k, terminal (code k out i) = t ∧ Represents (code k out i) R := by
  induction path with
  | base a b => exact ⟨seed k a b,base_sound (starts k a b)⟩
  | @snoc sign port oldR _ t ih =>
    obtain ⟨i,_,fit⟩ := ih
    exact ⟨next k sign i t,next_sound (successors k sign i t) fit⟩

end Seven.AlternatingPath
