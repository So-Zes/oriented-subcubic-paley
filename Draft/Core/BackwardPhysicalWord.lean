module

public import Draft.Core.WordHalves
public import Draft.Core.WordIntervals
public import Draft.Core.OpenExtraction

@[expose] public section

/-! # A prefix from the other leaf reads the oriented suffix backwards -/

namespace Seven.PathWord

open Finset

theorem signed_last (G : ArcPin.ArcSet) (x y : ℕ) (xs : List ℕ) :
    signedPath G y (xs++[x])=signedPath G x xs++[(x,dir G x y)] := by
  induction xs with
  | nil => rfl
  | cons a tail ih =>
    cases tail with
    | nil => rfl
    | cons b rest =>
      exact congrArg (List.cons (a, dir G a b)) ih

theorem reverse_signed (G : ArcPin.ArcSet) (o : Oriented G) (x y : ℕ) (mid : List ℕ)
    (chain : (x::(mid++[y])).IsChain (Nb G)) :
    OpenWord.backward y (signedPath G y (x::mid))=signedPath G x (y::mid.reverse) := by
  induction mid generalizing x with
  | nil =>
    have edge := (List.isChain_cons_cons.1 chain).1
    have rev := (sarc_dir edge).symm.eq_dir o
    change [(y,!(dir G x y))]=[(y,dir G y x)]
    rw [rev]
  | cons z mid ih =>
    obtain ⟨edge,rest⟩ := List.isChain_cons_cons.1 chain
    have rev := (sarc_dir edge).symm.eq_dir o
    change OpenWord.backward y (signedPath G y (z::mid))++[(z,!(dir G x z))]=_
    rw [ih z rest,List.reverse_cons]
    exact (congrArg (fun a => signedPath G z (y::mid.reverse)++[(z,a)]) rev).trans (signed_last G z x (y::mid.reverse)).symm

namespace OpenWord

theorem backward_length (last : ℕ) (xs : List (ℕ × Bool)) : (backward last xs).length=xs.length := by
  induction xs with
  | nil => rfl
  | cons p xs ih => cases p; simp [backward,ih]

theorem backward_append (last : ℕ) (xs ys : List (ℕ × Bool)) :
    backward last (xs++ys)=backward last ys++backward (nextName last ys) xs := by
  induction xs with
  | nil => simp [backward]
  | cons p xs ih =>
    obtain ⟨v,s⟩ := p
    have next : nextName last (xs++ys)=nextName (nextName last ys) xs := by cases xs <;> rfl
    simp only [List.cons_append,backward,ih,next,List.append_assoc]

theorem backward_segment (last : ℕ) (xs : List (ℕ × Bool)) (b : ℕ) :
    segment (backward last xs) 0 (xs.length-b)=backward last (segment xs b xs.length) := by
  let before := xs.take b
  let after := xs.drop b
  have cut : before++after=xs := List.take_append_drop ..
  have split : backward last xs=backward last after++backward (nextName last after) before :=
    (congrArg (backward last) cut.symm).trans (backward_append last before after)
  have len : (backward last after).length=xs.length-b := (backward_length ..).trans List.length_drop
  have tail : segment xs b xs.length=after := by
    change after.take (xs.length-b)=after
    rw [←(show after.length=xs.length-b from List.length_drop),List.take_length]
  rw [tail,segment,Nat.sub_zero,List.drop_zero,split,←len,List.take_left]

end OpenWord
end Seven.PathWord
