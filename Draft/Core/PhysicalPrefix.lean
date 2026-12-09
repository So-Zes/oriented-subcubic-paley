module

public import Draft.Core.NormalizedSegment
public import Draft.Core.OpenCoordinates
public import Draft.Core.OrdinaryFront
public import Draft.Core.WordHalves
public import Draft.Core.WordSegments

@[expose] public section

/-! # A common exterior-colour front before the first unclosed run -/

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

theorem closed_start (ok : (R).Admissible ps) (absent : ∀ a ∈ C.openVariables, ¬Nb G a (v 0)) :
    MarkedLeaf G V C.arms (v 0) := by
  have positive := extent_pos sel
  obtain ⟨a,b,S,outA,outB⟩ := (endpoint_stars sel ctx).1
  have here := entry_inside sel (i:=0) (Nat.zero_le _)
  have first := entry_pos sel ctx (i:=0) (Nat.zero_le _)
  have room : sel.range.BeforeRun 0 := by
    cases r : sel.range with
    | fork | fullPath => trivial
    | truncation => exact (sel.anchor_start r).1
  have mark {p : ℕ} (near : Nb G (v 0) p) (off : p ∉ V) : p ∈ C.arms := by
    by_contra no
    rcases unmarked_in_segment T ctx C here near off no (fun used => absent _ used near.symm)
      (first.symm ▸ room) with ⟨pin,hp,rfl⟩ | branch
    · have bound := (sel.allowed_interior (pinned_range T ctx d clean hK oH dH same ok hp here near.symm)).1
      omega
    · have shape := branch_in_segment (first.symm ▸ room) branch
      have bound := (fork_indices shape).2.1
      omega
  exact ⟨here,_,a,b,S,entry_inside sel (by omega),mark S.nb₂ outA,mark S.nb₃ outB⟩

theorem leaf_colours {xs : List ℕ} {last x : ℕ} (Y : ColourChange) (f : ℕ → Colour)
    (required : QMap C.conditions f) (leaf : MarkedLeaf G V C.arms x) :
    ∃ U : Colours, 3≤U.card ∧ ∀ g : ℕ → Colour, (∀ z, z ∉ C.openVariables → g z=Y.labels (f z)) →
      U ⊆ (Y.word (C.word (zone sel) ctx.oriented xs last)).palette g x := by
  obtain ⟨on,i,a,b,star,iOn,markA,markB⟩ := leaf
  let palette (z : ℕ) := ((C.marked (zone sel) ctx.oriented).palette f z).map Y.labels.toEmbedding
  have five {z : ℕ} (hz : z ∈ C.arms) : (palette z).card=5 := (card_map _).trans (C.mark_five (zone sel) ctx.oriented required hz)
  have off {z : ℕ} (hz : z ∈ C.arms) : z ∉ V := by
    obtain ⟨c,hc,rfl⟩ := mem_image.1 hz
    exact fun inside => (C.occurrence ctx.oriented hc).2.2.1 ((zone sel).sites inside)
  have counts := inter_count (palette a) (palette b)
  rw [five markA,five markB] at counts
  refine ⟨palette a ∩ palette b,by omega,?_⟩
  intro g agrees
  rw [C.changed_leaf (zone sel) ctx.oriented Y f g agrees on star iOn (off markA) (off markB)]
  simp only [MoveFamily.Choices.changedContact,ite_eq_left markA,ite_eq_left markB]
  exact Finset.Subset.rfl

theorem physical_prefix (ok : (R).Admissible ps) {xs : List ℕ} {last : ℕ} (order : xs++[last]=nodes sel)
    (Y : ColourChange) (f : ℕ → Colour) (required : QMap C.conditions f) {k : ℕ} (positive : 0<k)
    (bound : k ≤ sel.extent) (leaf : MarkedLeaf G V C.arms (v 0))
    (regular : ∀ i, 0 < i → i<k → sel.range.BeforeRun i ∧ ∀ a, Interior G V (v i) a → a ∉ C.openVariables) :
    let W := Y.word (C.word (zone sel) ctx.oriented xs last)
    ∃ U : Colours, 5≤U.card ∧ (k=1 → 6≤U.card) ∧ ∀ g : ℕ → Colour,
      (∀ z, z ∉ C.openVariables → g z=Y.labels (f z)) → U ⊆ OpenWord.front (W.palette g) (segment W.path 0 k) univ := by
  let W := Y.word (C.word (zone sel) ctx.oriented xs last)
  have chart := word_chart ctx C order Y
  have endBound : k≤W.path.length := chart.length.symm ▸ bound
  have bodyLength := segment_length (i:=1) W.path endBound
  obtain ⟨M,mark,allowed⟩ := leaf_colours (T:=T) (ctx:=ctx) (C:=C) (xs:=xs) (last:=last) Y f required leaf
  let t := Y.sign (bond 0)
  let seed := spread t M
  have six : 6 ≤ seed.card := spread_six t mark
  obtain ⟨ls,legal,reads⟩ := normalized_segment T ctx d clean hK oH dH same C ok (xs:=xs) (last:=last)
    Y f required (segment W.path 1 k) 1 t false (by decide) (by omega) (chart.order bound)
    (fun nonempty => by
      have l := List.length_pos_iff.2 nonempty
      have uncut := sel.extent_le
      change Y.sign (bond 0)=!(Y.sign (bond 1))
      rw [(full_index sel ctx).alternating ctx.oriented (i:=0) (by omega),Y.sign_not])
    (fun j hj => regular (1+j) (by omega) (by omega)) (by intro h; contradiction)
  refine ⟨OneOpen.ordinary t seed ls,OneOpen.ordinary_five t seed ls legal six,?_,?_⟩
  · rintro rfl
    have empty : segment W.path 1 1=[] := by simp [PathWord.segment]
    have read := reads (Y.labels ∘ f) (fun _ _ => rfl)
    rw [empty] at read
    cases ls with
    | nil => exact six
    | cons => exact read.elim
  · intro g agree
    change _ ⊆ OpenWord.front (W.palette g) (segment W.path 0 k) univ
    rw [chart.head positive bound,OpenWord.front]
    apply OneOpen.ordinary_sound (reads g agree)
    intro y hy
    obtain ⟨x,hx,edge⟩ := mem_spread.1 hy
    exact mem_spread.2 ⟨x,mem_inter.2 ⟨mem_univ _,allowed g agree hx⟩,edge⟩

theorem six_before_cut (ok : (R).Admissible ps) {xs : List ℕ} {last : ℕ} (order : xs++[last]=nodes sel)
    (Y : ColourChange) (f : ℕ → Colour) (required : QMap C.conditions f) {k : ℕ} (positive : 0<k)
    (bound : k ≤ sel.extent) (leaf : MarkedLeaf G V C.arms (v 0))
    (regular : ∀ i, 0 < i → i<k → sel.range.BeforeRun i ∧ ∀ a, Interior G V (v i) a → a ∉ C.openVariables)
    (lastMark : 1<k → ∀ a, Interior G V (v (k-1)) a → a ∈ C.arms) :
    let W := Y.word (C.word (zone sel) ctx.oriented xs last)
    ∃ U : Colours, 6≤U.card ∧ ∀ g : ℕ → Colour, (∀ z, z ∉ C.openVariables → g z=Y.labels (f z)) →
      U ⊆ OpenWord.front (W.palette g) (segment W.path 0 k) univ := by
  by_cases exactly : k=1
  · obtain ⟨U,_,six,draw⟩ := physical_prefix T ctx d clean hK oH dH same C ok order Y f required positive bound leaf regular
    exact ⟨U,six exactly,draw⟩
  let W := Y.word (C.word (zone sel) ctx.oriented xs last)
  have chart := word_chart ctx C order Y
  have pos : 0<k-1 := by omega
  have hi : k-1 < sel.extent := by omega
  obtain ⟨U,five,_,draw⟩ := physical_prefix T ctx d clean hK oH dH same C ok order Y f required pos hi.le leaf
    (fun i il ir => regular i il (by omega))
  obtain ⟨a,here⟩ := interior_star sel ctx pos hi
  have arm := lastMark (by omega) a here
  obtain ⟨l,flag,read⟩ := C.normalized_letter (xs:=xs) (last:=last) (zone sel) ctx.oriented Y f required here
    ((regular _ pos (by omega)).2 _ here)
  let M := CleanWindow.view (OneOpen.palette (Y.sign (dir G a (v (k-1)))) l)
  have plain : OneOpen.pinned l=false := by simpa only [arm,not_true_eq_false,decide_false] using flag
  have size : M.card=5 := by
    simpa only [M,plain,Bool.false_eq_true,ite_false] using (OneOpen.ordinary_size (Y.sign (dir G a (v (k-1)))) l)
  let t := Y.sign (bond (k-1))
  have inter := inter_count U M
  refine ⟨spread t (U∩M),spread_six _ (by omega),?_⟩
  intro g agree
  change _ ⊆ OpenWord.front (W.palette g) (segment W.path 0 k) univ
  rw [←segment_join W.path (Nat.zero_le (k-1)) (Nat.sub_le ..),OpenWord.front_append,chart.head (by omega) bound]
  have empty : segment W.path (k-1+1) k=[] := by simp [PathWord.segment,show k-1+1=k by omega]
  rw [empty]
  intro z hz
  obtain ⟨x,hx,edge⟩ := mem_spread.1 hz
  have inM := (mem_inter.1 hx).2
  exact mem_spread.2 ⟨x,mem_inter.2 ⟨draw g agree (mem_inter.1 hx).1,(read g agree).symm ▸ inM⟩,edge⟩

end Seven.LegCut
