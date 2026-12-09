module

public import Draft.Core.ClosedRunPrefix

@[expose] public section

/-! # Continuing a six-colour prefix after its short runs have closed -/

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

theorem gap_five (ok : (R).Admissible ps) {xs : List ℕ} {last : ℕ} (order : xs++[last]=nodes sel)
    (Y : ColourChange) (f : ℕ → Colour) (req : QMap C.conditions f) {i j : ℕ} (lo : 0 < i) (inside : i≤j) (bound : j ≤ sel.extent)
    {A : Finset ℕ} (sub : A ⊆ C.openVariables) {L : ArcPin.ArcSet} {U : Colours} (size : 6≤U.card)
    (draw : (Y.word (C.word (zone sel) ctx.oriented xs last)).PrefixDraw (Y.labels ∘ f) A L i U)
    (regular : ∀ h, i≤h → h<j → OrdinaryAt (T:=T) C h) :
    let W := Y.word (C.word (zone sel) ctx.oriented xs last)
    ∃ B : Colours, 5≤B.card ∧ W.PrefixDraw (Y.labels ∘ f) A L j B := by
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
  refine ⟨OneOpen.ordinary t U ls,OneOpen.ordinary_five t U ls legal size,?_⟩
  intro y hy base outside
  obtain ⟨x,hx,fromX⟩ := OneOpen.ordinary_origin t U ls hy
  obtain ⟨g,keep,arcs,atX⟩ := draw x hx base outside
  have agree (z : ℕ) (hz : z ∉ C.openVariables) : g z=Y.labels (f z) :=
    (keep z (fun h => hz (sub h))).trans (outside z hz)
  refine ⟨g,keep,arcs,?_⟩
  rw [←segment_join W.path (Nat.zero_le i) inside,OpenWord.front_append]
  exact OneOpen.ordinary_sound (read g agree) (singleton_subset_iff.2 atX) fromX

theorem gap_six (ok : (R).Admissible ps) {xs : List ℕ} {last : ℕ} (order : xs++[last]=nodes sel)
    (Y : ColourChange) (f : ℕ → Colour) (req : QMap C.conditions f) {i j : ℕ} (lo : 0 < i) (inside : i≤j) (bound : j ≤ sel.extent)
    {A : Finset ℕ} (sub : A ⊆ C.openVariables) {L : ArcPin.ArcSet} {U : Colours} (size : 6≤U.card)
    (draw : (Y.word (C.word (zone sel) ctx.oriented xs last)).PrefixDraw (Y.labels ∘ f) A L i U)
    (regular : ∀ h, i≤h → h<j → OrdinaryAt (T:=T) C h)
    (marked : i<j → ∀ a, Interior G V (v (j-1)) a → a ∈ C.arms) :
    let W := Y.word (C.word (zone sel) ctx.oriented xs last)
    ∃ B : Colours, 6≤B.card ∧ W.PrefixDraw (Y.labels ∘ f) A L j B := by
  by_cases eq : i=j
  · exact eq ▸ ⟨U,size,draw⟩
  have lt : i<j := by omega
  let W := Y.word (C.word (zone sel) ctx.oriented xs last)
  have chart := word_chart ctx C order Y
  obtain ⟨V',five,earlier⟩ := gap_five T ctx d clean hK oH dH same C ok order Y f req lo (by omega : i≤j-1)
    (by omega) sub size draw (fun z hl hr => regular z hl (by omega))
  obtain ⟨a,here⟩ := interior_star sel ctx (i:=j-1) (by omega) (by omega)
  have mark := marked lt a here
  obtain ⟨l,kind,pal⟩ := C.normalized_letter (xs:=xs) (last:=last) (zone sel) ctx.oriented Y f req here
    ((regular _ (by omega) (by omega)).2 _ here)
  let armType := Y.sign (dir G a (v (j-1)))
  let mask := CleanWindow.view (OneOpen.palette armType l)
  have mFlag : OneOpen.pinned l=false := by simpa only [mark,not_true_eq_false,decide_false] using kind
  have mSize : mask.card=5 := by simpa only [mask,mFlag,Bool.false_eq_true,ite_false] using OneOpen.ordinary_size armType l
  have total := inter_count V' mask
  let s := Y.sign (bond (j-1))
  refine ⟨spread s (V'∩mask),spread_six _ (by omega),?_⟩
  intro y hy base outside
  obtain ⟨x,both,edge⟩ := mem_spread.1 hy
  obtain ⟨g,keep,arcs,atX⟩ := earlier x (mem_inter.1 both).1 base outside
  have agree (z : ℕ) (hz : z ∉ C.openVariables) : g z=Y.labels (f z) :=
    (keep z (fun h => hz (sub h))).trans (outside z hz)
  refine ⟨g,keep,arcs,?_⟩
  rw [←segment_join W.path (Nat.zero_le (j-1)) (Nat.sub_le ..),OpenWord.front_append,
    chart.head (by omega) bound,show segment W.path (j-1+1) j=[] by simp [PathWord.segment,show j-1+1=j by omega]]
  exact mem_spread.2 ⟨x,mem_inter.2 ⟨atX,(pal g agree).symm ▸ (mem_inter.1 both).2⟩,edge⟩

end Seven.LegCut
