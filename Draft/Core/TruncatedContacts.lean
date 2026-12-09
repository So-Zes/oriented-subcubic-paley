module

public import Draft.Core.SelectedWordSigns
public import Draft.Core.OpenCoordinates

@[expose] public section

/-! # The two terminal contacts in a truncated physical word -/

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

theorem marks_before_cut (ok : (R).Admissible ps) {k l i a : ℕ} (shape : sel.range=.truncation k l)
    (hi : i ≤ sel.extent) (near : Nb G a (v i)) (marked : a ∈ C.arms) : i<k := by
  obtain ⟨c,hc,rfl⟩ := mem_image.1 marked
  obtain ⟨m,hm,hit⟩ := C.mem_marks.1 hc
  obtain ⟨real,_,_,owner,_,_⟩ := (T.family.valid m hm).residual ctx.oriented hit
  obtain ⟨_,firstOn,lastOn⟩ := T.names _ hm
  have ownerOn : c.owner ∈ V := owner.elim (fun eq => eq.symm ▸ firstOn) (fun eq => eq.symm ▸ lastOn)
  let M := C.marked (zone sel) ctx.oriented
  have sameOwner : c.owner=v i := (M.owner_of_site ownerOn marked real.star.nb₁).symm.trans
    (M.owner_of_site (entry_inside sel hi) marked near)
  have cPos : pos sel c.owner=i := (congrArg (pos sel) sameOwner).trans (entry_pos sel ctx hi)
  have positions : pos sel m.firstSite=i ∨ pos sel m.lastSite=i :=
    owner.elim (fun eq => Or.inl (eq ▸ cPos)) (fun eq => Or.inr (eq ▸ cPos))
  by_cases sing : m.first=m.last
  · have source := (ordinary_base T ctx.oriented hm sing).2
    have loc : pos sel m.firstSite=i := positions.elim id (fun e => (congrArg (pos sel) source).trans e)
    have placed := (places sel m).1
    have bound := single_shape T ctx.oriented hm sing
    rw [shape] at bound
    change place sel m<k at bound
    rw [←source,loc,min_self,max_self] at placed
    simpa only [placed,ite_self] using bound
  · have cases' := run_shape T ctx d clean hm sing
    rw [shape] at cases'
    change (_=k ∧ _=l) ∨ (_=0 ∧ _<k) at cases'
    rcases cases' with anchor | early
    · have posK := (sel.anchor_start shape).1
      have atStart := (places sel m).1
      rw [anchor.1,ite_eq_right (Nat.ne_of_gt posK)] at atStart
      have notAllowed : ¬sel.range.Allows (place sel m) := by
        rw [shape,atStart]
        change ¬(0<k ∧ k+2≤k)
        omega
      have open' := stays_open T ctx d clean hK oH dH same C ok hm sing notAllowed
      have free := (mem_filter.1 open').2.2
      simp [LegMove.residual,free,sing] at hit
    · omega

include ctx in
theorem interior_with_open {i a : ℕ} (lo : 0 < i) (hi : i<sel.extent)
    (active : a ∈ C.openVariables) (near : Nb G a (v i)) : Interior G V (v i) a := by
  have off : a ∉ V := fun h => (zone sel).outside _ (mem_sdiff.1 active).1 ((zone sel).sites h)
  obtain ⟨b,on,_,p,q,star,pOn,qOn⟩ := interior_star sel ctx lo hi
  rcases (star.nb a).1 near.symm with eq | eq | rfl
  · exact False.elim (off (eq.symm ▸ pOn))
  · exact False.elim (off (eq.symm ▸ qOn))
  · exact ⟨on,off,p,q,star,pOn,qOn⟩

theorem terminal_contacts (ok : (R).Admissible ps) {k l b : ℕ} (shape : sel.range=.truncation k l)
    (bOpen : b ∈ C.openVariables) (near : Nb G b (v l)) :
    ∃ p, p≠b ∧ Nb G p (v l) ∧ p ∉ C.arms ∧
      ∀ (Y : ColourChange) (f g : ℕ → Colour) (xs : List ℕ) (last : ℕ),
      (∀ z, z ∉ C.openVariables → g z=Y.labels (f z)) →
      (Y.word (C.word (zone sel) ctx.oriented xs last)).palette g (v l)=
        row (Y.sign (dir G b (v l))) (g b) ∩ row (Y.sign (dir G b (v l))) (g p) := by
  have total := sel.truncation_extent shape
  have size := sel.anchor_start shape
  have offB : b ∉ V := fun h => (zone sel).outside _ (mem_sdiff.1 bOpen).1 ((zone sel).sites h)
  have noMark (p : ℕ) (nb : Nb G p (v l)) : p ∉ C.arms := fun marked => by
    have tooSmall := marks_before_cut T ctx d clean hK oH dH same C ok shape total.ge nb marked
    omega
  obtain ⟨b₁,b₂,star,off₁,off₂⟩ := (endpoint_stars sel ctx).2
  rw [total] at star
  have prev : v (l-1) ∈ V := entry_inside sel (by omega)
  have finish (p : ℕ) (S : Star G (v l) (v (l-1)) b p) (offP : p ∉ V) :
      p≠b ∧ Nb G p (v l) ∧ p ∉ C.arms ∧
      ∀ (Y : ColourChange) (f g : ℕ → Colour) (xs : List ℕ) (last : ℕ),
      (∀ z, z ∉ C.openVariables → g z=Y.labels (f z)) →
      (Y.word (C.word (zone sel) ctx.oriented xs last)).palette g (v l)=
        row (Y.sign (dir G b (v l))) (g b) ∩ row (Y.sign (dir G b (v l))) (g p) := by
    have sameSign : dir G b (v l)=dir G p (v l) := by
      have eq := (endpoint_types sel ctx (extent_pos sel) offB offP).2
      rw [total] at eq
      exact eq near S.nb₃.symm
    refine And.intro S.bc.symm (And.intro S.nb₃.symm (And.intro (noMark _ S.nb₃.symm) ?_))
    intro Y f g xs last agree
    rw [C.changed_leaf (zone sel) ctx.oriented Y f g agree (entry_inside sel total.ge) S prev offB offP]
    simp only [MoveFamily.Choices.changedContact,ite_eq_right (noMark b near),
      ite_eq_right (noMark p S.nb₃.symm),sameSign]
  rcases (star.nb b).1 near.symm with eq | rfl | rfl
  · exact False.elim (offB (eq.symm ▸ prev))
  · exact ⟨b₂,finish _ star off₂⟩
  · exact ⟨b₁,finish _ star.swap off₁⟩

end Seven.LegCut
