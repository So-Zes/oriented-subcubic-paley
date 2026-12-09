module

public import Draft.Core.KeptRunPrefix
public import Draft.Core.RecolouredGap

@[expose] public section

/-! # Propagating a retained arm across a gap of marked and pinned sites -/

variable {scalarRows : Seven.OneOpen.State → ℕ}

namespace Seven.OneOpen

open Finset CleanWindow PathWord

theorem row_scan (t : Bool) (U : Front) (ls : List Letter) (j : Slot) :
    (scan t U ls).2 j=ordinary t (U j) ls := by
  induction ls generalizing t U with
  | nil => rfl
  | cons l ls ih => exact ih (!t) (advance t l U)

end Seven.OneOpen

namespace Seven.LegCut

open Finset InducedClusters PathWord MoveFamily.Choices

variable {G : ArcPin.ArcSet} {K : Finset ℕ} {u w : ℕ} {mid : List ℕ} {br : Option (ℕ × ℕ)}
    {legs : TreeLegs G K u w mid br} {girth : Girth5 G} {sel : (legs.runIndex girth).Selection}
variable (T : MoveCatalog G K (sites sel) (arms sel)) (ctx : TreeContext G K) (d : Subcubic G)
    (clean : NoGoodRun G K) (hK : K ⊆ supp G) (oH : Oriented T.family.graph) (dH : Subcubic T.family.graph)
    (same : SameSupport T.family.graph) {ps : List ArcPin} (C : T.family.Choices ps)
local notation "v" => atIndex sel
local notation "R" => reduction T ctx d clean hK oH dH same
local notation "bond" => RouteIndex.bond G v

theorem indexed_gap [OneOpen.Tables scalarRows] (ok : (R).Admissible ps) {xs : List ℕ} {last : ℕ} (order : xs++[last]=nodes sel)
    (Y : ColourChange) (f : ℕ → Colour) (req : QMap C.conditions f) {i j a : ℕ} (lo : 0 < i) (inside : i≤j) (bound : j ≤ sel.extent)
    {A : Finset ℕ} (sub : A ⊆ C.openVariables) {L : ArcPin.ArcSet} {U : OneOpen.Front}
    (state : OneOpen.Covered (Y.sign (bond (i-1))) false U)
    (draw : (Y.word (C.word (zone sel) ctx.oriented xs last)).IndexedDraw (Y.labels ∘ f) A L i a U)
    (regular : ∀ h, i≤h → h<j → OrdinaryAt (T:=T) C h) :
    let W := Y.word (C.word (zone sel) ctx.oriented xs last)
    ∃ V p, OneOpen.Covered (Y.sign (bond (j-1))) p V ∧ W.IndexedDraw (Y.labels ∘ f) A L j a V := by
  let W := Y.word (C.word (zone sel) ctx.oriented xs last)
  have chart := word_chart ctx C order Y
  have lens := segment_length (i:=i) W.path (chart.length.symm ▸ bound)
  let t := Y.sign (bond (i-1))
  obtain ⟨ls,legal,read⟩ := normalized_segment T ctx d clean hK oH dH same C ok (xs:=xs) (last:=last) Y f req
    (segment W.path i j) i t false lo (by omega) (chart.order bound)
    (fun nonempty => by
      have live := List.length_pos_iff.2 nonempty
      have lim := sel.extent_le
      have turn := (full_index sel ctx).alternating ctx.oriented (i:=i-1) (by omega)
      rw [show i-1+1=i by omega] at turn
      simp only [t,turn,Y.sign_not])
    (fun z hz => regular _ (by omega) (by omega)) (by intro h; contradiction)
  have start := chart.head (by omega : i-1<j) bound
  have lastEntry := chart.end_entry (by omega : i-1<j) bound
  rw [show i-1+1=i by omega] at start
  have lastOn := (List.getLast_congr (List.cons_ne_nil _ _) (by rw [start]; simp) start.symm).trans lastEntry
  have side : (OneOpen.scan t U ls).1=Y.sign (bond (j-1)) := ((read (Y.labels ∘ f) (fun _ _ => rfl)).scan_last U (v (i-1))).trans (congrArg Prod.snd lastOn)
  obtain ⟨p,live⟩ := OneOpen.scan_covered state ls legal
  refine ⟨(OneOpen.scan t U ls).2,p,side ▸ live,?_⟩
  intro k y hy base outside ga
  rw [OneOpen.row_scan] at hy
  obtain ⟨x,hx,fromX⟩ := OneOpen.ordinary_origin t (U k) ls hy
  obtain ⟨g,keep,arcs,atX⟩ := draw k x hx base outside ga
  have agree (z : ℕ) (hz : z ∉ C.openVariables) : g z=Y.labels (f z) :=
    (keep z (fun h => hz (sub h))).trans (outside z hz)
  refine ⟨g,keep,arcs,?_⟩
  rw [←segment_join W.path (Nat.zero_le i) inside,OpenWord.front_append]
  exact OneOpen.ordinary_sound (read g agree) (singleton_subset_iff.2 atX) fromX

theorem indexed_gap_clear [OneOpen.Tables scalarRows] (ok : (R).Admissible ps) {xs : List ℕ} {last : ℕ} (order : xs++[last]=nodes sel)
    (Y : ColourChange) (f : ℕ → Colour) (req : QMap C.conditions f) {i j a : ℕ} (lo : 0 < i) (inside : i≤j) (bound : j ≤ sel.extent)
    {A : Finset ℕ} (sub : A ⊆ C.openVariables) {L : ArcPin.ArcSet} {U : OneOpen.Front}
    (state : OneOpen.Covered (Y.sign (bond (i-1))) false U)
    (draw : (Y.word (C.word (zone sel) ctx.oriented xs last)).IndexedDraw (Y.labels ∘ f) A L i a U)
    (regular : ∀ h, i≤h → h<j → OrdinaryAt (T:=T) C h)
    (marked : i<j → ∀ z, Interior G (sites sel) (v (j-1)) z → z ∈ C.arms) :
    let W := Y.word (C.word (zone sel) ctx.oriented xs last)
    ∃ V, OneOpen.Covered (Y.sign (bond (j-1))) false V ∧ W.IndexedDraw (Y.labels ∘ f) A L j a V := by
  by_cases equal : i=j
  · exact equal ▸ ⟨U,state,draw⟩
  let W := Y.word (C.word (zone sel) ctx.oriented xs last)
  have chart := word_chart ctx C order Y
  obtain ⟨B,p,old,atB⟩ := indexed_gap T ctx d clean hK oH dH same C ok order Y f req lo (by omega : i≤j-1)
    (by omega) sub state draw (fun z hl hr => regular z hl (by omega))
  obtain ⟨z,here⟩ := interior_star sel ctx (i:=j-1) (by omega) (by omega)
  have mark := marked (by omega) z here
  obtain ⟨l,kind,pal⟩ := C.normalized_letter (xs:=xs) (last:=last) (zone sel) ctx.oriented Y f req here
    ((regular _ (by omega) (by omega)).2 _ here)
  have plain : OneOpen.pinned l=false := by simpa only [mark,not_true_eq_false,decide_false] using kind
  obtain ⟨_,_,_,_,star,_,_⟩ := here
  obtain ⟨arm,prev⟩ := internal_signs sel ctx (i:=j-1) (by omega) (by omega) star.nb₃.symm
  let t := Y.sign (bond (j-1-1))
  have armType : Y.sign (dir G z (v (j-1)))=t := congrArg Y.sign (arm.trans prev.symm)
  have turn : (!t)=Y.sign (bond (j-1)) := by simp only [t,prev,Y.sign_not,Bool.not_not]
  have after := OneOpen.step_covered old l (Or.inr plain)
  rw [plain,turn] at after
  refine ⟨OneOpen.advance t l B,after,?_⟩
  intro k y hy base outside ga
  obtain ⟨x,both,xy⟩ := mem_spread.1 hy
  obtain ⟨g,keep,arcs,atX⟩ := atB k x (mem_inter.1 both).1 base outside ga
  have agree (b : ℕ) (hz : b ∉ C.openVariables) : g b=Y.labels (f b) :=
    (keep b (fun h => hz (sub h))).trans (outside b hz)
  have letter := (mem_inter.1 both).2
  rw [←armType,←pal g agree] at letter
  refine ⟨g,keep,arcs,?_⟩
  rw [←segment_join W.path (Nat.zero_le (j-1)) (Nat.sub_le ..),OpenWord.front_append,
    chart.head (by omega) bound,show segment W.path (j-1+1) j=[] by simp [PathWord.segment,show j-1+1=j by omega]]
  exact mem_spread.2 ⟨x,mem_inter.2 ⟨atX,letter⟩,turn ▸ xy⟩

end Seven.LegCut
