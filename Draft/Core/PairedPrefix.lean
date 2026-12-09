module

public import Draft.Core.ClosedRunPrefix
public import Draft.Core.ShortRunBasis

@[expose] public section

/-! # Reading both starting arms up to their first closing site -/

variable {scalarRows : Seven.OneOpen.State → ℕ}

namespace Seven.TwoOpen

theorem last_side {t : Bool} (U : Front) (ls : List OneOpen.Letter) (V : OneOpen.Front) :
    (scan t U ls).1=(OneOpen.scan t V ls).1 := by
  induction ls generalizing U V t with
  | nil => rfl
  | cons l ls ih => exact ih (advance t l U) (OneOpen.advance t l V)

end Seven.TwoOpen

namespace Seven.LegCut

open Finset InducedClusters PathWord MoveFamily.Choices

variable {G : ArcPin.ArcSet} {K : Finset ℕ} {u w : ℕ} {mid : List ℕ} {br : Option (ℕ × ℕ)}
    {legs : TreeLegs G K u w mid br} {girth : Girth5 G} {sel : (legs.runIndex girth).Selection}
variable (T : MoveCatalog G K (sites sel) (arms sel)) (ctx : TreeContext G K) (d : Subcubic G)
    (clean : NoGoodRun G K) (hK : K ⊆ supp G) (oH : Oriented T.family.graph) (dH : Subcubic T.family.graph)
    (same : SameSupport T.family.graph) {ps : List ArcPin} (C : T.family.Choices ps)
local notation "v" => atIndex sel
local notation "V" => sites sel
local notation "R" => reduction T ctx d clean hK oH dH same
local notation "bond" => RouteIndex.bond G v

theorem paired_prefix [OneOpen.Tables scalarRows] [TwoOpen.Tables scalarRows] (ok : (R).Admissible ps) {xs : List ℕ} {last : ℕ} (order : xs++[last]=nodes sel)
    (Y : ColourChange) (f : ℕ → Colour) (req : QMap C.conditions f)
    {j a b : ℕ} (positive : 0 < j) (bound : j ≤ sel.extent) (c : Colour) (diff : a≠b)
    (openA : a ∈ C.openVariables) (openB : b ∈ C.openVariables)
    (nbA : Nb G a (v 0)) (nbB : Nb G b (v 0)) (initialA : Y.sign (dir G a (v 0))=true)
    (initialB : Y.sign (dir G b (v 0))=true)
    (regular : ∀ i, 0 < i → i < j → sel.range.BeforeRun i ∧ ∀ z, Interior G V (v i) z → z ∉ C.openVariables) :
    let W := Y.word (C.word (zone sel) ctx.oriented xs last)
    ∃ U p, TwoOpen.Covered (ShortRun.family c) (Y.sign (bond (j-1))) p U ∧
      ∀ (g : ℕ → Colour), (∀ z, z ∉ C.openVariables → g z=Y.labels (f z)) → ∀ k,
        g a=ShortRun.longColour c k → g b=ShortRun.shortColour c k →
        U k ⊆ OpenWord.front (W.palette g) (segment W.path 0 j) univ := by
  let W := Y.word (C.word (zone sel) ctx.oriented xs last)
  let t := Y.sign (bond 0)
  let U := TwoOpen.start (TwoOpen.origin (ShortRun.family c)) t
  have chart := word_chart ctx C order Y
  have lens := segment_length (i:=1) W.path (chart.length.symm ▸ bound)
  have total := sel.extent_le
  obtain ⟨ls,legal,reads⟩ := normalized_segment T ctx d clean hK oH dH same C ok (xs:=xs) (last:=last)
    Y f req (segment W.path 1 j) 1 t false (by decide) (by omega) (chart.order bound)
    (fun nonempty => by
      have l := List.length_pos_iff.2 nonempty
      change Y.sign (bond 0)=!(Y.sign (bond 1))
      rw [(full_index sel ctx).alternating ctx.oriented (i:=0) (by omega),Y.sign_not])
    (fun i hi => regular (1+i) (by omega) (by omega)) (by intro h; contradiction)
  have start := chart.head positive bound
  have tail := chart.end_entry positive bound
  have lastOn := (List.getLast_congr (List.cons_ne_nil _ _) (by rw [start]; simp) start.symm).trans tail
  let M : OneOpen.Front := fun _ => ∅
  have flag : (TwoOpen.scan t U ls).1=Y.sign (bond (j-1)) := (TwoOpen.last_side U ls M).trans
    (((reads (Y.labels ∘ f) (fun _ _ => rfl)).scan_last M (v 0)).trans (congrArg Prod.snd lastOn))
  have scope := ShortRun.charts.2.1 c
  obtain ⟨p,state⟩ := TwoOpen.scan_covered scope (TwoOpen.start_covered scope t) ls legal
  refine ⟨(TwoOpen.scan t U ls).2,p,flag ▸ state,?_⟩
  intro g agree k ga gb
  have atStart := pair_end_palette C (zone sel) ctx (xs:=xs) (last:=last) Y f openA openB
    (entry_inside sel (i:=0) (Nat.zero_le _)) (entry_inside sel (i:=1) (by omega))
    ((full_index sel ctx).next 0 (by omega)) nbA.symm nbB.symm diff g agree
  rw [initialA,initialB,ga,gb] at atStart
  change _ ⊆ OpenWord.front (W.palette g) (segment W.path 0 j) univ
  rw [start,OpenWord.front]
  apply TwoOpen.propagate (reads g agree) U
  intro x hx
  obtain ⟨z,hz,arc⟩ := mem_spread.1 hx
  exact mem_spread.2 ⟨z,mem_inter.2 ⟨mem_univ _,atStart.symm ▸ (ShortRun.start c k z).1 hz⟩,arc⟩

end Seven.LegCut
