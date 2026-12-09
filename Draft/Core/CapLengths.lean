module

public import Draft.Core.CapFrame
public import Draft.Core.MoveLimbs
public import Draft.Core.ThetaCosts

@[expose] public section

/-! # Weights of the six physical incidences of an end piece

Each width is the number of deleted arm vertices in its actual lift. The
three lists of these lifted vertices give the compatible theta lengths
of §13.4 directly in the original graph.
-/

namespace Seven

open Finset

variable {G E : ArcPin.ArcSet} {K X : Finset ℕ} {F : MoveFamily G K X}

namespace MoveFamily

noncomputable def width (o : Oriented G) (legal : Oriented F.graph) (e : ℕ × ℕ) : Fin 3 :=
  ⟨(vertices o legal e.1 e.2).length,by
    classical
    by_cases edge : Nb F.graph e.1 e.2
    · exact Nat.lt_succ_of_le (path_data o legal edge).2.1
    · simp [vertices,edge]⟩

end MoveFamily
namespace CapFrame

/-- The sixth index is unused for a length-one closing limb. -/
def edge (C : CapFrame E) : Fin 6 → ℕ × ℕ :=
  ![(C.x,C.a),(C.a,C.y),(C.x,C.b),(C.b,C.y),(C.x,if C.long then C.t else C.y),(C.t,C.y)]

def active (C : CapFrame E) (i : Fin 6) := i≠5 ∨ C.long=true

theorem edge_present (C : CapFrame E) (i : Fin 6) (hi : C.active i) : Nb E (C.edge i).1 (C.edge i).2 := by
  have last := C.last
  fin_cases i
  · exact C.xa
  · exact C.ay
  · exact C.xb
  · exact C.by_
  · change Nb E C.x (if C.long then C.t else C.y)
    cases flag : C.long <;> simp only [flag,Bool.false_eq_true,ite_false,ite_true] at last ⊢
    exacts [last,last.1]
  · have flag := hi.resolve_left (by decide)
    simp only [flag,ite_true] at last
    exact last.2

theorem edge_injective (C : CapFrame E) {i j : Fin 6} (ai : C.active i) (aj : C.active j)
    (eq : Endpoints (C.edge i) (C.edge j).1 (C.edge j).2) : i=j := by
  have names := C.names
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,List.nodup_nil,not_or,and_true] at names
  unfold active at ai aj
  fin_cases i <;> fin_cases j <;> try rfl
  all_goals cases flag : C.long <;> simp [edge,Endpoints,flag] at eq ai aj <;> grind

noncomputable def cost (C : CapFrame E) (o : Oriented G) (legal : Oriented F.graph) (i : Fin 6) :=
  MoveFamily.width o legal (C.edge i)

theorem compatible (C : CapFrame E) (sub : E ⊆ F.graph) (o : Oriented G) (legal : Oriented F.graph)
    (girth : Girth5 G) (sep : NoSharedPentagon G) :
    let W := C.cost o legal
    Theta.Compatible (1+(W 0).val+(W 1).val) (1+(W 2).val+(W 3).val)
      (Theta.lastLength C.long (W 4) (W 5)) := by
  have nd := C.names
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,List.nodup_nil,not_or,and_true] at nd
  let v := MoveFamily.vertices o legal
  let p := MoveFamily.limb v C.x C.a C.y
  let q := MoveFamily.limb v C.x C.b C.y
  have make {u : ℕ} (xu : Nb E C.x u) (uy : Nb E u C.y) (nd' : [C.x,u,C.y].Nodup) :=
    MoveFamily.two_edges o legal nd' (xu.mono sub) (uy.mono sub)
  have pathP := make C.xa C.ay (by simp; grind)
  have pathQ := make C.xb C.by_ (by simp; grind)
  have pair {u z : ℕ} (hu : u ∈ supp E) (hz : z ∈ supp E) (nd' : [C.x,C.y,u,z].Nodup) :=
    MoveFamily.limb_disjoint o legal nd' (supp_mono sub hu) (supp_mono sub hz)
  have pq := pair C.xa.right_mem C.xb.right_mem (by simp; grind)
  have all {r : List ℕ} (R : Theta.Path G C.x C.y r) (pr : Theta.Apart p r) (qr : Theta.Apart q r) :
      Theta.Compatible p.length q.length r.length :=
    Theta.compatible pathP pathQ R pq pr qr (by simp [p,MoveFamily.limb]) (by simp [q,MoveFamily.limb]) girth sep
  have last := C.last
  cases flag : C.long with
  | false =>
    simp only [flag,Bool.false_eq_true,ite_false] at last
    have r := (MoveFamily.path_data o legal (last.mono sub)).1
    have pr := MoveFamily.direct_disjoint o legal (by simp; grind : [C.x,C.y,C.a].Nodup) (supp_mono sub C.xa.right_mem)
    have qr := MoveFamily.direct_disjoint o legal (by simp; grind : [C.x,C.y,C.b].Nodup) (supp_mono sub C.xb.right_mem)
    simpa [p,q,v,MoveFamily.limb,cost,edge,MoveFamily.width,Theta.lastLength,flag,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using all r pr qr
  | true =>
    simp only [flag,ite_true] at last
    have pathR := make last.1 last.2 (by simp; grind)
    have pr := pair C.xa.right_mem last.1.right_mem (by simp; grind)
    have qr := pair C.xb.right_mem last.1.right_mem (by simp; grind)
    simpa [p,q,v,MoveFamily.limb,cost,edge,MoveFamily.width,Theta.lastLength,flag,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using all pathR pr qr

theorem cost_lower (C : CapFrame E) (sub : E ⊆ F.graph) (o : Oriented G) (legal : Oriented F.graph)
    (girth : Girth5 G) (sep : NoSharedPentagon G) :
    let W := C.cost o legal
    2 ≤ Theta.counted C.long (W 0) (W 1) (W 2) (W 3) (W 4) (W 5) ∧
      (Theta.noRun C.long (W 0) (W 1) (W 2) (W 3) (W 4) (W 5) →
        3 ≤ Theta.counted C.long (W 0) (W 1) (W 2) (W 3) (W 4) (W 5)) :=
  Theta.counted_lower _ _ _ _ _ _ _ (C.compatible sub o legal girth sep)

end CapFrame
end Seven
