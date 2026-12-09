module

public import Draft.Core.OrdinaryWordSegment
public import Draft.Core.OneOpenLetters
public import Draft.Core.NormalizedLetters
public import Draft.Core.SelectedWordSigns

@[expose] public section

/-! # A legal numeric M/P word for each ordinary physical path segment

The graph determines both the order and the signs. The resulting list
of letters is independent of the free open-arm colours. It can therefore
be passed to the one-open and two-open state charts.
-/

namespace Seven.LegCut

open Finset PathWord InducedClusters MoveFamily.Choices

variable {G : ArcPin.ArcSet} {K : Finset ℕ} {u w : ℕ} {mid : List ℕ} {br : Option (ℕ × ℕ)}
    {legs : TreeLegs G K u w mid br} {girth : Girth5 G} {sel : (legs.runIndex girth).Selection}
variable (T : MoveCatalog G K (sites sel) (arms sel)) (ctx : TreeContext G K) (d : Subcubic G)
    (clean : NoGoodRun G K) (hK : K ⊆ supp G) (oH : Oriented T.family.graph) (dH : Subcubic T.family.graph)
    (same : SameSupport T.family.graph) {ps : List ArcPin} (C : T.family.Choices ps)
local notation "R" => reduction T ctx d clean hK oH dH same
local notation "V" => sites sel
local notation "v" => atIndex sel
local notation "bond" => RouteIndex.bond G v

def FixedSite (i : ℕ) : Prop := ∃ a, Interior G V (v i) a ∧ a ∉ C.arms ∧ a ∉ C.openVariables ∧
  sel.range.BeforeRun i

theorem normalized_segment (ok : (R).Admissible ps) {xs : List ℕ} {last : ℕ} (Y : ColourChange)
    (f : ℕ → Colour) (required : QMap C.conditions f) (body : List (ℕ × Bool)) (offset : ℕ) (t previous : Bool)
    (positive : 0<offset) (bound : offset+body.length ≤ sel.extent)
    (order : ∀ j (hj : j<body.length), body[j]=(v (offset+j),Y.sign (bond (offset+j))))
    (initial : body≠[] → t=!(Y.sign (bond offset)))
    (regular : ∀ j<body.length, sel.range.BeforeRun (offset+j) ∧
      ∀ a, Interior G V (v (offset+j)) a → a ∉ C.openVariables)
    (prior : previous=true → FixedSite T C (offset-1)) :
    ∃ ls, OneOpen.Legal previous ls ∧ ∀ g : ℕ → Colour,
      (∀ w, w ∉ C.openVariables → g w=Y.labels (f w)) →
      OneOpen.Reads ((Y.word (C.word (zone sel) ctx.oriented xs last)).palette g) t body ls := by
  induction body generalizing offset t previous with
  | nil => exact ⟨[],trivial,fun _ _ => trivial⟩
  | cons row tail ih =>
    have rowEq := order 0 (by simp)
    change row=(v offset,Y.sign (bond offset)) at rowEq
    subst row
    change offset+(tail.length+1) ≤ sel.extent at bound
    have upper : offset<sel.extent := by omega
    have tEq := initial (by simp)
    have headRoom := regular 0 (by simp)
    simp only [Nat.add_zero] at headRoom
    obtain ⟨a,here⟩ := interior_star sel ctx positive upper
    have clear := headRoom.2 a here
    obtain ⟨l,flag,letter⟩ := C.normalized_letter (xs:=xs) (last:=last) (zone sel) ctx.oriented Y f required here clear
    obtain ⟨on,aOff,p,q,star,pOn,qOn⟩ := here
    have current : Y.sign (dir G a (v offset))=t := by
      rw [(internal_signs sel ctx positive upper star.nb₃.symm).1,Y.sign_not,tEq]
    have transition : previous=false ∨ OneOpen.pinned l=false := by
      cases previous with
      | false => exact Or.inl rfl
      | true =>
        right
        rw [flag]
        by_cases marked : a ∈ C.arms
        · simp [marked]
        exfalso
        obtain ⟨b,bHere,bFree,bClosed,bRoom⟩ := prior rfl
        obtain ⟨before,bOff,bp,bq,old,_,_⟩ := bHere
        have ix := entry_pos sel ctx (i:=offset-1) (by omega)
        have iy := entry_pos sel ctx upper.le
        have dist := segment_spacing T ctx d clean hK oH dH same C ok before old.nb₃ bOff bFree bClosed
          (ix.symm ▸ bRoom) on star.nb₃ aOff marked clear (iy.symm ▸ headRoom.1) (by rw [ix,iy]; omega)
        rw [ix,iy,Nat.dist_eq_sub_of_le (Nat.sub_le ..)] at dist
        omega
    have nextOrder (j : ℕ) (hj : j<tail.length) : tail[j]=(v (offset+1+j),Y.sign (bond (offset+1+j))) := by
      have eq := order (j+1) (by simpa using hj)
      change tail[j]=(v (offset+(j+1)),Y.sign (bond (offset+(j+1)))) at eq
      simpa only [show offset+(j+1)=offset+1+j by omega] using eq
    have nextRegular (j : ℕ) (hj : j<tail.length) : sel.range.BeforeRun (offset+1+j) ∧
        ∀ a, Interior G V (v (offset+1+j)) a → a ∉ C.openVariables := by
      simpa only [show offset+(j+1)=offset+1+j by omega] using regular (j+1) (by simpa using hj)
    have nextType (live : tail≠[]) : (!t)=!(Y.sign (bond (offset+1))) := by
      have size := List.length_pos_iff.2 live
      have room := sel.extent_le
      rw [tEq,Bool.not_not,(full_index sel ctx).alternating ctx.oriented (i:=offset) (by omega),Y.sign_not]
    have nextPrior (pin : OneOpen.pinned l=true) : FixedSite T C (offset+1-1) := by
      have free := of_decide_eq_true (flag ▸ pin)
      have keep : Interior G V (v offset) a := ⟨on,aOff,p,q,star,pOn,qOn⟩
      rw [show offset+1-1=offset by omega]
      exact ⟨a,keep,free,clear,headRoom.1⟩
    obtain ⟨ls,legal,reads⟩ := ih (offset+1) (!t) (OneOpen.pinned l) (by omega) (by omega)
      nextOrder nextType nextRegular nextPrior
    refine ⟨l::ls,⟨transition,legal⟩,?_⟩
    intro g agree
    refine ⟨by rw [tEq,Bool.not_not],?_,reads g agree⟩
    rw [letter g agree,current]

end Seven.LegCut
