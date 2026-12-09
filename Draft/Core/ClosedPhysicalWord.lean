module

public import Draft.Core.ClosedSiteSpacing
public import Draft.Core.SelectedWordSigns

@[expose] public section

/-! # The closed full-path and fork word from the selected physical pins

Every interior site has one off-path contact. A scan from the active
leaf therefore gives the closed-word grammar: a fixed contact can be
followed only by a marked contact. This includes a fixed branch port.
-/

namespace Seven.LegCut

open Finset InducedClusters PathWord MoveFamily.Choices

variable {G : ArcPin.ArcSet} {K : Finset ℕ} {u w : ℕ} {mid : List ℕ} {br : Option (ℕ × ℕ)}
    {legs : TreeLegs G K u w mid br} {girth : Girth5 G} {sel : (legs.runIndex girth).Selection}
variable (T : MoveCatalog G K (sites sel) (arms sel)) (ctx : TreeContext G K) (d : Subcubic G)
    (clean : NoGoodRun G K) (hK : K ⊆ supp G) (oH : Oriented T.family.graph) (dH : Subcubic T.family.graph)
    (same : SameSupport T.family.graph) {ps : List ArcPin} (C : T.family.Choices ps)
local notation "R" => reduction T ctx d clean hK oH dH same
local notation "v" => atIndex sel
local notation "V" => sites sel

private theorem closed_scan (ok : (R).Admissible ps) (entire : sel.Entire) (closed : C.openVariables=∅)
    (body : List (ℕ × Bool)) (offset : ℕ) (previous : Bool) (positive : 0<offset)
    (length : offset+body.length=sel.extent)
    (ordered : ∀ i (hi : i<body.length), body[i].1=v (offset+i))
    (before : previous=true → ∃ a, Interior G V (v (offset-1)) a ∧ a ∉ C.arms) :
    ClosedBody G V C.arms previous body := by
  induction body generalizing offset previous with
  | nil => exact .nil _
  | cons row tail ih =>
    rcases row with ⟨x,s⟩
    have xAt := ordered 0 (by simp)
    change x=v (offset+0) at xAt
    subst x
    change offset+(tail.length+1)=sel.extent at length
    have total : offset+1+tail.length=sel.extent := by omega
    have inRange : offset<sel.extent := by omega
    obtain ⟨a,here⟩ := interior_star sel ctx positive inRange
    have next (j : ℕ) (hj : j<tail.length) : tail[j].1=v (offset+1+j) := by
      have eq := ordered (j+1) (by simpa using hj)
      simpa only [List.getElem_cons_succ,show offset+(j+1)=offset+1+j by omega] using eq
    by_cases arm : a ∈ C.arms
    · exact .mark here arm (ih (offset+1) false (by omega) total next (by intro h; contradiction))
    · have free : previous=false := by
        cases previous with
        | false => rfl
        | true =>
          obtain ⟨b,pre,hb⟩ := before rfl
          obtain ⟨xOn,bOff,p,q,star,_,_⟩ := pre
          obtain ⟨yOn,aOff,r,t,other,_,_⟩ := here
          have px := entry_pos sel ctx (i:=offset-1) (by omega)
          have py := entry_pos sel ctx (i:=offset) inRange.le
          have distance := unmarked_distance T ctx d clean hK oH dH same C ok entire closed
            xOn star.nb₃ bOff hb yOn other.nb₃ aOff arm (by rw [px,py]; omega)
          rw [px,py,Nat.dist_eq_sub_of_le (Nat.sub_le ..)] at distance
          omega
      subst previous
      exact .fixed here arm (ih (offset+1) true (by omega) total next (by
        intro _
        refine ⟨a,?_,arm⟩
        rw [show offset+1-1=offset by omega]
        exact here))

theorem closed_physical (ok : (R).Admissible ps) (entire : sel.Entire) (closed : C.openVariables=∅)
    {xs : List ℕ} {last : ℕ} (order : xs++[last]=nodes sel) :
    (C.word (zone sel) ctx.oriented xs last).FrontCertificate := by
  let path := signedPath G last xs
  have total : xs.length=sel.extent := by
    have sameLength := congrArg List.length order
    rw [List.length_append,List.length_singleton,nodes_length] at sameLength
    omega
  have length : path.length=sel.extent := (signed_length G last xs).trans total
  have atPos (j : ℕ) (hj : j<path.length) : path[j].1=v j := by
    have hj' : j<xs.length := by rwa [show path.length=xs.length from signed_length G last xs] at hj
    exact congrArg Prod.fst (word_bond sel order hj')
  have finish : last=v sel.extent := by
    have bound : sel.extent<(xs++[last]).length := by simp [total]
    have same := (getElem_congr order (rfl : sel.extent=sel.extent) bound).trans (entry_eq sel sel.extent le_rfl)
    rw [List.getElem_append_right (by omega)] at same
    simpa only [total,Nat.sub_self,List.getElem_cons_zero] using same
  have ends := marked_ends T ctx d clean hK oH dH same C ok entire closed
  cases decomp : path with
  | nil =>
    have pos := extent_pos sel
    have zero := congrArg List.length decomp
    simp only [List.length_nil] at zero
    omega
  | cons row body =>
    rcases row with ⟨x,s⟩
    have bodyLen : 1+body.length=sel.extent := by rw [decomp,List.length_cons] at length; omega
    have ordered : ∀ j (hj : j<((x,s)::body).length), ((x,s)::body)[j].1=v j := decomp ▸ atPos
    have first := ordered 0 (by simp)
    change x=v 0 at first
    apply C.closed_word (zone sel) ctx.oriented decomp closed (first.symm ▸ ends.1) (finish.symm ▸ ends.2)
    apply closed_scan T ctx d clean hK oH dH same C ok entire closed body 1 false (by decide) bodyLen
    · intro j hj
      have e := ordered (j+1) (by simpa using hj)
      simpa only [List.getElem_cons_succ,Nat.add_comm 1 j] using e
    · intro h
      contradiction

end Seven.LegCut
