module

public import Draft.Core.SelectedWordOrder

@[expose] public section

/-! # The physical signs on a complete or truncated word

Path arcs alternate. An internal arm points into its owner exactly
when the owner's outgoing path bond points backwards. At an endpoint
the two directions from the off-path neighbours agree, including a
mixed leaf of the blocking tree.
-/

namespace Seven.RouteIndex

variable {G : ArcPin.ArcSet} {K : Finset ℕ} {D : ℕ} {v : ℕ → ℕ} (I : RouteIndex G K D v)

def bond (G : ArcPin.ArcSet) (v : ℕ → ℕ) (i : ℕ) := dir G (v i) (v (i+1))

include I

theorem arm_sign (o : Oriented G) {i a : ℕ} (positive : 0 < i) (below : i<D) (edge : Nb G a (v i)) :
    dir G a (v i)=!(bond G v i) := by
  obtain ⟨s,pure⟩ := pure_iff.1 (I.internal i below positive)
  have arm := (pure _ edge.symm).symm.eq_dir o
  have next := (pure _ (I.next i below)).eq_dir o
  exact arm.symm.trans (congrArg Bool.not next)

theorem alternating (o : Oriented G) {i : ℕ} (next : i+1<D) : bond G v i=!(bond G v (i+1)) :=
  I.arm_sign o (Nat.succ_pos _) next (I.next i (by omega))

/-- The signs at a blocked endpoint agree for all neighbours other than the path neighbour. -/
theorem end_sign (ctx : TreeContext G K) {i j a b : ℕ} (hi : i≤D) (hj : j≤D) (joined : Nb G (v i) (v j))
    (first : Nb G a (v i)) (last : Nb G b (v i)) (af : a≠v j) (bf : b≠v j) : dir G a (v i)=dir G b (v i) := by
  have blocks := (ctx.induced (I.inside i hi) (I.inside j hj) joined).1
  rcases blocks.2 with out | into
  · exact ((sarc_false.2 (out a af first.symm)).eq_dir ctx.oriented).symm.trans ((sarc_false.2 (out b bf last.symm)).eq_dir ctx.oriented)
  · exact ((sarc_true.2 (into a af first.symm)).eq_dir ctx.oriented).symm.trans ((sarc_true.2 (into b bf last.symm)).eq_dir ctx.oriented)

end Seven.RouteIndex

namespace Seven.LegCut

open Finset RouteIndex

variable {G : ArcPin.ArcSet} {K : Finset ℕ} {u w : ℕ} {mid : List ℕ} {br : Option (ℕ × ℕ)}
    {legs : TreeLegs G K u w mid br} {girth : Girth5 G} (sel : (legs.runIndex girth).Selection)
local notation "I" => legs.runIndex girth
local notation "v" => atIndex sel

theorem word_bond {xs : List ℕ} {last : ℕ} (order : xs++[last]=nodes sel) {j : ℕ} (hj : j<xs.length) :
    (PathWord.signedPath G last xs)[j]'(by rw [PathWord.signed_length]; exact hj) = (v j,bond G v j) := by
  have sizes := congrArg List.length order
  rw [List.length_append,List.length_singleton,nodes_length] at sizes
  have first : xs[j]=v j := by
    calc
      xs[j] = (xs++[last])[j]'(by simp; omega) := (List.getElem_append_left hj).symm
      _ = v j := by simpa only [order] using entry_eq sel j (by omega)
  have next : (xs++[last])[j+1]'(by simp; omega)=v (j+1) := by
    simpa only [order] using entry_eq sel (j+1) (by omega)
  exact (PathWord.signed_entry G last hj).trans (by rw [first,next]; rfl)

theorem internal_signs (ctx : TreeContext G K) {i p : ℕ} (lo : 0 < i) (hi : i<sel.extent) (contact : Nb G p (v i)) :
    dir G p (v i)=!(bond G v i) ∧ bond G v (i-1)=!(bond G v i) := by
  have route := full_index sel ctx
  have mid := hi.trans_le sel.extent_le
  have turn := route.alternating ctx.oriented (i:=i-1) (by omega)
  rw [show i-1+1=i by omega] at turn
  exact ⟨route.arm_sign ctx.oriented lo mid contact,turn⟩

theorem endpoint_types (ctx : TreeContext G K) (positive : 0<sel.extent) {a b : ℕ}
    (outA : a ∉ sites sel) (outB : b ∉ sites sel) :
    (Nb G a (v 0) → Nb G b (v 0) → dir G a (v 0)=dir G b (v 0)) ∧
      (Nb G a (v sel.extent) → Nb G b (v sel.extent) → dir G a (v sel.extent)=dir G b (v sel.extent)) := by
  have route := full_index sel ctx
  have seen {i : ℕ} (hi : i ≤ sel.extent) : v i ∈ sites sel := by
    rw [←nodes_sites,←entry_eq sel i hi]
    exact List.mem_toFinset.2 (List.getElem_mem ..)
  have away {z : ℕ} (off : z ∉ sites sel) {i : ℕ} (hi : i ≤ sel.extent) : z≠v i := fun e => off (e.symm ▸ seen hi)
  have bound := sel.extent_le
  have last := (route.next (sel.extent-1) (by omega)).symm
  rw [show sel.extent-1+1=sel.extent by omega] at last
  exact ⟨fun x y => route.end_sign ctx (Nat.zero_le _) (by omega) (route.next 0 (by omega)) x y
    (away outA (by omega)) (away outB (by omega)),
    fun x y => route.end_sign ctx bound (by omega) last x y (away outA (by omega)) (away outB (by omega))⟩

end Seven.LegCut
