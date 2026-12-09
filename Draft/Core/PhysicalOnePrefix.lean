module

public import Draft.Core.SingleOpenEnd
public import Draft.Core.PhysicalPrefix
public import Draft.Core.OneOpenTransfer

@[expose] public section

/-! # An A front at the end of an ordinary interval following an open leaf -/

variable {scalarRows : Seven.OneOpen.State → ℕ}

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

def OpenReach (W : OpenWord) (f : ℕ → Colour) (a k : ℕ) (U : OneOpen.Front) : Prop :=
  ∀ g : ℕ → Colour, (∀ z, z ∉ W.openArms → g z=f z) → ∀ j, g a=OneOpen.arm j →
    U j ⊆ OpenWord.front (W.palette g) (segment W.path 0 k) univ

theorem one_prefix [OneOpen.Tables scalarRows] (ok : (R).Admissible ps) {xs : List ℕ} {last : ℕ} (order : xs++[last]=nodes sel)
    (Y : ColourChange) (f : ℕ → Colour) (req : QMap C.conditions f) {k a : ℕ} (positive : 0<k) (bound : k ≤ sel.extent)
    (opened : a ∈ C.openVariables) (start : WithMark G V C.arms (v 0) (v 1) a) (fwd : Y.sign (dir G a (v 0))=true)
    (regular : ∀ i, 0 < i → i<k → sel.range.BeforeRun i ∧ ∀ b, Interior G V (v i) b → b ∉ C.openVariables) :
    let W := Y.word (C.word (zone sel) ctx.oriented xs last)
    ∃ U p, OneOpen.Covered (Y.sign (bond (k-1))) p U ∧ OpenReach W (Y.labels ∘ f) a k U := by
  let W := Y.word (C.word (zone sel) ctx.oriented xs last)
  let t := Y.sign (bond 0)
  have chart := word_chart ctx C order Y
  have bodyLength := segment_length (i:=1) W.path (chart.length.symm ▸ bound)
  obtain ⟨M,size,pal⟩ := single_end_palette (T:=T) (ctx:=ctx) (C:=C) (xs:=xs) (last:=last) Y f req opened start
  obtain ⟨ls,legal,reads⟩ := normalized_segment T ctx d clean hK oH dH same C ok (xs:=xs) (last:=last)
    Y f req (segment W.path 1 k) 1 t false (by decide) (by omega) (chart.order bound)
    (fun nonempty => by
      have l := List.length_pos_iff.2 nonempty
      have limit := sel.extent_le
      change Y.sign (bond 0)=!(Y.sign (bond 1))
      rw [(full_index sel ctx).alternating ctx.oriented (i:=0) (by omega),Y.sign_not])
    (fun i hi => regular (1+i) (by omega) (by omega)) (by intro h; contradiction)
  let I := OneOpen.start t M
  have head := chart.head positive bound
  have atEnd := chart.end_entry positive bound
  have lastOn := (List.getLast_congr (List.cons_ne_nil _ _) (by rw [head]; simp) head.symm).trans atEnd
  have flag := (reads (Y.labels ∘ f) (fun _ _ => rfl)).scan_last I (v 0)
  have val : (OneOpen.scan t I ls).1=Y.sign (bond (k-1)) := flag.trans (congrArg Prod.snd lastOn)
  obtain ⟨p,state⟩ := OneOpen.scan_covered (OneOpen.start_covered t size) ls legal
  refine ⟨(OneOpen.scan t I ls).2,p,val ▸ state,?_⟩
  intro g agree j gA
  change _ ⊆ OpenWord.front (W.palette g) (segment W.path 0 k) univ
  rw [head,OpenWord.front]
  apply OneOpen.follow (reads g agree) I j
  intro y hy
  obtain ⟨x,mask,xy⟩ := mem_spread.1 hy
  exact mem_spread.2 ⟨x,mem_inter.2 ⟨mem_univ _,by simpa only [W,pal g agree,fwd,gA] using mask⟩,xy⟩

theorem one_before_cut [OneOpen.Tables scalarRows] (ok : (R).Admissible ps) {xs : List ℕ} {last : ℕ} (order : xs++[last]=nodes sel)
    (Y : ColourChange) (f : ℕ → Colour) (req : QMap C.conditions f) {k a : ℕ} (positive : 0<k) (bound : k ≤ sel.extent)
    (opened : a ∈ C.openVariables) (start : WithMark G V C.arms (v 0) (v 1) a) (fwd : Y.sign (dir G a (v 0))=true)
    (regular : ∀ i, 0 < i → i<k → sel.range.BeforeRun i ∧ ∀ b, Interior G V (v i) b → b ∉ C.openVariables)
    (lastMark : 1<k → ∀ b, Interior G V (v (k-1)) b → b ∈ C.arms) :
    let W := Y.word (C.word (zone sel) ctx.oriented xs last)
    ∃ U, OneOpen.Covered (Y.sign (bond (k-1))) false U ∧ OpenReach W (Y.labels ∘ f) a k U := by
  let W := Y.word (C.word (zone sel) ctx.oriented xs last)
  have chart := word_chart ctx C order Y
  by_cases first : k=1
  · subst k
    obtain ⟨M,size,pal⟩ := single_end_palette (T:=T) (ctx:=ctx) (C:=C) (xs:=xs) (last:=last) Y f req opened start
    refine ⟨OneOpen.start (Y.sign (bond 0)) M,OneOpen.start_covered _ size,?_⟩
    intro g agree j gA
    change _ ⊆ OpenWord.front (W.palette g) (segment W.path 0 1) univ
    rw [chart.head (by decide) bound,show segment W.path 1 1=[] by simp [PathWord.segment]]
    intro y hy
    obtain ⟨x,permitted,xy⟩ := mem_spread.1 hy
    exact mem_spread.2 ⟨x,mem_inter.2 ⟨mem_univ _,by simpa only [W,pal g agree,fwd,gA] using permitted⟩,xy⟩
  have pos : 0<k-1 := by omega
  have hi : k-1<sel.extent := by omega
  obtain ⟨U,p,covered,reach⟩ := one_prefix T ctx d clean hK oH dH same C ok order Y f req pos hi.le opened
    start fwd (fun i l r => regular i l (by omega))
  obtain ⟨b,here⟩ := interior_star sel ctx pos hi
  have marked := lastMark (by omega) b here
  obtain ⟨l,kind,pal⟩ := C.normalized_letter (xs:=xs) (last:=last) (zone sel) ctx.oriented Y f req here
    ((regular _ pos (by omega)).2 _ here)
  have plain : OneOpen.pinned l=false := by simpa only [marked,not_true_eq_false,decide_false] using kind
  obtain ⟨_,_,_,_,star,_,_⟩ := here
  obtain ⟨arm,prev⟩ := internal_signs sel ctx pos hi star.nb₃.symm
  let t := Y.sign (bond (k-1-1))
  have armType : Y.sign (dir G b (v (k-1)))=t := congrArg Y.sign (arm.trans prev.symm)
  have turn : (!t)=Y.sign (bond (k-1)) := by simp only [t,prev,Y.sign_not,Bool.not_not]
  have after := OneOpen.step_covered covered l (Or.inr plain)
  rw [plain,turn] at after
  refine ⟨OneOpen.advance t l U,after,?_⟩
  intro g agree j gA
  change _ ⊆ OpenWord.front (W.palette g) (segment W.path 0 k) univ
  rw [←segment_join W.path (Nat.zero_le (k-1)) (Nat.sub_le ..),OpenWord.front_append,
    chart.head (by omega) bound,show segment W.path (k-1+1) k=[] by simp [PathWord.segment,show k-1+1=k by omega]]
  intro y hy
  obtain ⟨x,mask,xy⟩ := mem_spread.1 hy
  obtain ⟨old,letter⟩ := mem_inter.1 mask
  rw [←armType,←pal g agree] at letter
  exact mem_spread.2 ⟨x,mem_inter.2 ⟨reach g agree j gA old,letter⟩,turn ▸ xy⟩

end Seven.LegCut
