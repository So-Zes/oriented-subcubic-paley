module

public import Draft.Core.SmallModels

@[expose] public section

/-!
# Naming the five possible sites of an end cap

A cap has a fixed diamond, or an alternating square closed by an arc
or two-edge path. In the latter case the sign, the direction of the
closure and the presence of its subdivision vertex specify the model.
-/

namespace Seven.Bounded
open ChainEnds PairTable

inductive Cap where
  | diamond
  | square (back flip long : Bool)
  deriving DecidableEq

def Cap.arcs : Cap → Finset (Fin 5 × Fin 5)
  | .diamond => {(2,0),(2,1),(0,3),(1,3),(2,3)}
  | .square s r l => Seven.square (!s) 0 1 2 3 ∪ (closing 0 1 4 r l).toFinset

def Cap.first : Cap → Fin 5
  | .diamond => 0
  | .square .. => 2

def Cap.second : Cap → Fin 5
  | .diamond => 1
  | .square .. => 3

theorem Cap.terminals (c : Cap) : c.first ∈ supp c.arcs ∧ c.second ∈ supp c.arcs := by
  cases c with
  | diamond => decide +kernel
  | square s r l => cases s <;> cases r <;> cases l <;> decide +kernel

def joins {V : Type*} [DecidableEq V] (s : Bool) (a b x y : V) : Finset (V × V) :=
  if s then {(a,x),(y,b)} else {(x,a),(b,y)}

theorem ren_joins {V W : Type*} [DecidableEq V] [DecidableEq W]
    (g : V → W) (s : Bool) (a b x y : V) : ren g (joins s a b x y) = joins s (g a) (g b) (g x) (g y) := by
  cases s <;> simp [joins]

def named (vs : List ℕ) (i : Fin 5) : ℕ := names vs ⟨i.val,by omega⟩

theorem named_injective {vs : List ℕ} (h : vs.Nodup) : Function.Injective (named vs) := by
  intro i j eq
  exact Fin.ext (congrArg (fun v : Fin 8 => v.val) (names_injective h eq))

private theorem ren_square_cap (g : Fin 5 → ℕ) (s r l : Bool) :
    ren g (Cap.square (!s) r l).arcs =
      Seven.square s (g 0) (g 1) (g 2) (g 3) ∪ (closing (g 0) (g 1) (g 4) r l).toFinset := by
  rw [Cap.arcs,Bool.not_not,ren_union,ren_square,← arcsOf_eq_ren,arcs_closing]

theorem cap_copy {E : Finset (ℕ × ℕ)} {x y : ℕ} (piece : EndPiece E x y) :
    ∃ (c : Cap) (g : Fin 5 → ℕ), Function.Injective g ∧ E=ren g c.arcs ∧
      g c.first=x ∧ g c.second=y := by
  cases piece with
  | @diamond x y p q distinct =>
    let g := named [x,y,p,q]
    refine ⟨.diamond,g,named_injective distinct,?_,rfl,rfl⟩
    simp only [Cap.arcs,ren_insert,ren_singleton]
    rfl
  | @square s C a b x y cl ab xy hx hy ha hb =>
    let E := C ∪ Seven.square s a b x y
    obtain ⟨z,r,l,eq,za,zb,loc⟩ := closing_data cl (supp E)
    have sites : x ∈ supp E ∧ y ∈ supp E := by
      simp only [E,supp_union,Finset.mem_union,square_sites]
      tauto
    have zx : z ≠ x := fun h => loc.elim (fun v => hx (h ▸ v)) (fun n => n (h ▸ sites.1))
    have zy : z ≠ y := fun h => loc.elim (fun v => hy (h ▸ v)) (fun n => n (h ▸ sites.2))
    have distinct : [a,b,x,y,z].Nodup := by
      simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,List.nodup_nil,not_or,
        not_false_eq_true,and_true]
      exact ⟨⟨ab,fun h => hx (h ▸ ha),fun h => hy (h ▸ ha),za.symm⟩,
        ⟨fun h => hx (h ▸ hb),fun h => hy (h ▸ hb),zb.symm⟩,⟨xy,zx.symm⟩,zy.symm⟩
    let g := named [a,b,x,y,z]
    refine ⟨.square (!s) r l,g,named_injective distinct,?_,rfl,rfl⟩
    rw [ren_square_cap]
    change C ∪ Seven.square s a b x y = Seven.square s a b x y ∪ (closing a b z r l).toFinset
    rw [← eq,Finset.union_comm]

end Seven.Bounded
