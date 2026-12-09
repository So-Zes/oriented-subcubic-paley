module

public import Draft.Core.NormalizedSegment
public import Draft.Core.WordSegments

@[expose] public section

/-! # The first and last signs of the normalized physical path -/

namespace Seven.OneOpen

open PathWord

theorem Reads.scan_last {L : ℕ → Colours} {t : Bool} {body : List (ℕ × Bool)} {ls : List Letter}
    (h : Reads L t body ls) (U : Front) (v : ℕ) :
    (scan t U ls).1=(((v,t)::body).getLast (by simp)).2 := by
  induction body generalizing t ls U v with
  | nil =>
    cases ls with
    | nil => rfl
    | cons => exact h.elim
  | cons row body ih =>
    obtain ⟨w,sg⟩ := row
    cases ls with
    | nil => exact h.elim
    | cons l ls =>
      obtain ⟨rfl,_,rest⟩ := h
      exact ih rest (advance t l U) w

end Seven.OneOpen

namespace Seven.PathWord.ColourChange

theorem start_normalization (x : Colour) (s : Bool) : ∃ Y : ColourChange, Y.labels x=0 ∧ Y.sign s=true := by
  cases s with
  | true =>
    obtain ⟨σ,h,z⟩ := exists_aut_label x 0
    exact ⟨ofAut σ h,z,rfl⟩
  | false =>
    obtain ⟨σ,h,z⟩ := exists_aut_label (-x) 0
    exact ⟨negate.compose (ofAut σ h),z,rfl⟩

theorem of_changed_links (Y : ColourChange) {E : ArcPin.ArcSet} {g : ℕ → Colour}
    (h : QMap E (Y.labels.symm ∘ g)) : QMap (Y.graph E) g := by
  have good := (Y.qmap E _).2 h
  have back : Y.labels ∘ (Y.labels.symm ∘ g)=g := by
    funext w
    exact Y.labels.apply_symm_apply _
  exact back ▸ good

theorem read_incident (Y : ColourChange) {s : Bool} {a b : Colour} (h : incident (Y.sign s) a b) :
    incident s (Y.labels.symm a) (Y.labels.symm b) := by
  apply (Y.law s ..).1
  simpa only [sign,Equiv.apply_symm_apply] using h

end Seven.PathWord.ColourChange

namespace Seven.LegCut

open Finset PathWord InducedClusters MoveFamily.Choices

variable {G : ArcPin.ArcSet} {K : Finset ℕ} {u w : ℕ} {mid : List ℕ} {br : Option (ℕ × ℕ)}
    {legs : TreeLegs G K u w mid br} {girth : Girth5 G} {sel : (legs.runIndex girth).Selection}
variable (T : MoveCatalog G K (sites sel) (arms sel)) (ctx : TreeContext G K) (d : Subcubic G)
    (clean : NoGoodRun G K) (hK : K ⊆ supp G) (oH : Oriented T.family.graph) (dH : Subcubic T.family.graph)
    (same : SameSupport T.family.graph) {ps : List ArcPin} (C : T.family.Choices ps)
local notation "v" => atIndex sel
local notation "bond" => RouteIndex.bond G v

theorem complete_path_letters (ok : (reduction T ctx d clean hK oH dH same).Admissible ps)
    {xs : List ℕ} {last : ℕ} (order : xs++[last]=nodes sel) (Y : ColourChange) (f : ℕ → Colour)
    (required : QMap C.conditions f) (fixed : ∀ i, 0 < i → i<sel.extent → sel.range.BeforeRun i ∧
      ∀ a, Interior G (sites sel) (v i) a → a ∉ C.openVariables) :
    ∃ body ls, (Y.word (C.word (zone sel) ctx.oriented xs last)).path=(v 0,Y.sign (bond 0))::body ∧
      last=v sel.extent ∧ OneOpen.Legal false ls ∧
      (∀ U, (OneOpen.scan (Y.sign (bond 0)) U ls).1=Y.sign (bond (sel.extent-1))) ∧
      ∀ g : ℕ → Colour, (∀ z, z ∉ C.openVariables → g z=Y.labels (f z)) →
        OneOpen.Reads ((Y.word (C.word (zone sel) ctx.oriented xs last)).palette g) (Y.sign (bond 0)) body ls := by
  let path := (Y.word (C.word (zone sel) ctx.oriented xs last)).path
  have positive := extent_pos sel
  have chart := word_chart ctx C order Y
  have length : path.length=sel.extent := chart.length
  have numbered (i : ℕ) (hi : i<path.length) : path[i]=(v i,Y.sign (bond i)) := chart.entry i hi
  have finish : last=v sel.extent := chart.finish
  cases shape : path with
  | nil =>
    rw [shape,List.length_nil] at length
    omega
  | cons row tail =>
    have len : 1+tail.length=sel.extent := by rw [shape,List.length_cons] at length; omega
    have atPos : ∀ i (hi : i<(row::tail).length), (row::tail)[i]=(v i,Y.sign (bond i)) := shape ▸ numbered
    have first := atPos 0 (by simp)
    change row=(v 0,Y.sign (bond 0)) at first
    subst row
    obtain ⟨ls,allowed,reads⟩ := normalized_segment T ctx d clean hK oH dH same C ok (xs:=xs) (last:=last)
      Y f required tail 1 (Y.sign (bond 0)) false (by decide) len.le
      (fun j hj => by
        have next := atPos (j+1) (by simpa using hj)
        change tail[j]=(v (j+1),Y.sign (bond (j+1))) at next
        simpa only [Nat.add_comm 1 j] using next)
      (fun nonempty => by
        have size := List.length_pos_iff.2 nonempty
        have bound := sel.extent_le
        rw [(full_index sel ctx).alternating ctx.oriented (i:=0) (by omega),Y.sign_not])
      (fun j hj => fixed (1+j) (by omega) (by omega)) (by intro h; contradiction)
    refine ⟨tail,ls,shape,finish,allowed,?_,reads⟩
    intro U
    have scan := (reads (Y.labels ∘ f) (fun _ _ => rfl)).scan_last U (v 0)
    rw [List.getLast_eq_getElem] at scan
    have final := atPos (((v 0,Y.sign (bond 0))::tail).length-1) (by simp)
    rw [final] at scan
    simpa only [List.length_cons,show tail.length+1=sel.extent by omega] using scan

end Seven.LegCut
