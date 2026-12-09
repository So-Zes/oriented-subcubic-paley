module

public import Draft.Core.GateCoreData
public import Draft.Parts.Arcs.Transport

@[expose] public section

/-!
# Recognizing every numbered small gate up to a directed permutation

Each record supplies a model and a permutation of eight vertices. Comparing
the directed arc masks verifies its whole image. The only allowed additional
arc joins two different vertices of degree two.
-/

namespace Seven.GateCore

open Finset PairTable

def tag (w : ℕ) : Tag := Fin.ofNat 13 w

def perm (w : ℕ) (i : Fin 8) : Fin 8 := Fin.ofNat 8 ((w/13) >>> (3*i.val))

def moved (w : ℕ) := (arcs (tag w)).map fun e => (perm w e.1,perm w e.2)

def checked (l : List Edge) (w : ℕ) : Bool :=
  decide ((List.finRange 8).map (perm w)).Nodup && (packed (moved w) == packed l)

def SignedCopy (l : List Edge) : Prop :=
  ∃ j : Tag, ∃ g : Fin 8 → Fin 8, Function.Injective g ∧ ren g (arcs j).toFinset=l.toFinset

theorem checked_copy {l : List Edge} {w : ℕ} (ok : checked l w=true) : SignedCopy l := by
  obtain ⟨unique,bits⟩ := Bool.and_eq_true_iff.1 ok
  have nd : ((List.finRange 8).map (perm w)).Nodup := of_decide_eq_true unique
  have inj : Function.Injective (perm w) := by
    intro i j eq
    have h {k : Fin 8} : k.val < ((List.finRange 8).map (perm w)).length := by simp
    have atIndex : ((List.finRange 8).map (perm w))[i.val]'h =
        ((List.finRange 8).map (perm w))[j.val]'h := by simpa using eq
    exact Fin.ext (nd.getElem_inj_iff.1 atIndex)
  refine ⟨tag w,perm w,inj,?_⟩
  have names : ren (perm w) (arcs (tag w)).toFinset=(moved w).toFinset :=
    (arcsOf_eq_ren (perm w) (arcs (tag w))).symm
  rw [names]
  ext e
  simp only [List.mem_toFinset,←bit_iff (moved w),←bit_iff l,beq_iff_eq.1 bits]

def inspect (l : List Edge) := checked l ((shapes.lookup (packed l)).getD 0)

def thin (l : List Edge) := (List.finRange 8).filter fun v => deg l.toFinset v=2

def inspected (l : List Edge) := inspect l && ((thin l).all fun x => (thin l).all fun y =>
  x==y || (x,y) ∈ l || (y,x) ∈ l || inspect ((x,y)::l))

set_option maxRecDepth 10000 in
private theorem diamonds : ∀ r k, inspected (diamond r k)=true := by decide +kernel

set_option maxRecDepth 10000 in
private theorem forwards : ∀ r k t s, inspected (four false r k t s)=true := by decide +kernel

set_option maxRecDepth 10000 in
private theorem backwards : ∀ r k t s, inspected (four true r k t s)=true := by decide +kernel

set_option maxRecDepth 10000 in
private theorem sporadics : (sporadic.all fun l => inspected l && inspected (l.map Prod.swap))=true := by
  decide +kernel

theorem shape_checked {l : List Edge} (shape : Shape l) : inspected l=true := by
  cases shape with
  | gamma r k => exact diamonds r k
  | square s r k t z => cases s with | false => exact forwards r k t z | true => exact backwards r k t z
  | spor l h => exact (Bool.and_eq_true_iff.1 (List.all_eq_true.1 sporadics l h)).1
  | reversed l h => exact (Bool.and_eq_true_iff.1 (List.all_eq_true.1 sporadics l h)).2

theorem shape_copy {l : List Edge} (shape : Shape l) : SignedCopy l :=
  checked_copy (Bool.and_eq_true_iff.1 (shape_checked shape)).1

theorem necklace_copy {l : List Edge} (shape : Shape l) {x y : Fin 8}
    (tx : deg l.toFinset x=2) (ty : deg l.toFinset y=2) (diff : x≠y)
    (old : (x,y) ∉ l) (opp : (y,x) ∉ l) : SignedCopy ((x,y)::l) := by
  have both := (Bool.and_eq_true_iff.1 (shape_checked shape)).2
  have hx : x ∈ thin l := by simp [thin,tx]
  have hy : y ∈ thin l := by simp [thin,ty]
  have test := List.all_eq_true.1 (List.all_eq_true.1 both x hx) y hy
  apply checked_copy (w := (shapes.lookup (packed ((x,y)::l))).getD 0)
  simpa [diff,old,opp,inspect] using test

def bicliqueList (m : BicliqueTable.Mask) : List Edge := (List.finRange 9).map fun i =>
  let e := BicliqueTable.edge m i
  (Fin.castAdd 2 e.1,Fin.castAdd 2 e.2)

def bicliqueTest (m : BicliqueTable.Mask) : Bool :=
  BicliqueTable.live.testBit m.val || checked (bicliqueList m) bicliques[m.val]!

end Seven.GateCore
