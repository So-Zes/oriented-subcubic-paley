module

public import Draft.Core.DoubleMinimal
public import Draft.Core.TreeClosure
public import Draft.Core.SquareStrategies
public import Draft.Parts.Arcs.Transport

@[expose] public section

/-!
# Signed binary-tree replacements

A six-vertex model supplies all five arc directions. Its two internal
vertices have degree three and its four leaves exactly restore the four
incidences lost on deleting the patch.
-/

namespace Seven
namespace SignedTree

def edge (s : Bool) (u v : Fin 6) : Fin 6 × Fin 6 := if s then (u,v) else (v,u)

def model (o : Fin 32) : Finset (Fin 6 × Fin 6) :=
  {edge (o.val.testBit 0) 4 0, edge (o.val.testBit 1) 4 1, edge (o.val.testBit 2) 5 2,
   edge (o.val.testBit 3) 5 3, edge (o.val.testBit 4) 4 5}

private theorem oriented : ∀ o : Fin 32, Oriented (model o) := by
  unfold Oriented
  decide +kernel

private theorem degrees : ∀ (o : Fin 32) (v : Fin 6), deg (model o) v = if v.val < 4 then 1 else 3 := by
  decide +kernel

private theorem support : ∀ (o : Fin 32) (v : Fin 6), v ∈ supp (model o) := by
  decide +kernel

private theorem touch : ∀ (o : Fin 32) (e : Fin 6 × Fin 6), e ∈ model o →
    e.1 = 4 ∨ e.1 = 5 ∨ e.2 = 4 ∨ e.2 = 5 := by decide +kernel

private theorem directions : ∀ o : Fin 32, SArc (model o) (o.val.testBit 4) 4 5 ∧
    SArc (model o) (o.val.testBit 0) 4 0 ∧ SArc (model o) (o.val.testBit 1) 4 1 ∧
    SArc (model o) (o.val.testBit 2) 5 2 ∧ SArc (model o) (o.val.testBit 3) 5 3 := by
  decide +kernel

end SignedTree

namespace DoublePatch

variable {G : Finset (ℕ × ℕ)} {X : Finset ℕ} (P : DoublePatch G X) (o : Fin 32)

def treeNames : Fin 6 → ℕ := ![P.ends 0,P.ends 1,P.ends 2,P.ends 3,P.z,P.w]

theorem treeNames_injective : Function.Injective P.treeNames := by
  have sz (i : Fin 4) : P.z ≠ P.ends i := (P.end_ne_z i).symm
  have sw (i : Fin 4) : P.w ≠ P.ends i := (P.end_ne_w i).symm
  intro a b eq
  fin_cases a <;> fin_cases b <;>
    simp_all [treeNames, P.ends.injective.eq_iff, P.end_ne_z, P.end_ne_w, P.zw, P.zw.symm]

def treeArcs : Finset (ℕ × ℕ) := ren P.treeNames (SignedTree.model o)

def tree : Finset (ℕ × ℕ) := del G X ∪ P.treeArcs o

private theorem tree_touches {e : ℕ × ℕ} (h : e ∈ P.treeArcs o) :
    e.1 = P.z ∨ e.1 = P.w ∨ e.2 = P.z ∨ e.2 = P.w := by
  obtain ⟨a,ha,rfl⟩ := mem_ren.1 h
  rcases SignedTree.touch o a ha with k | k | k | k <;> rw [k] <;> simp [treeNames]

private theorem tree_arcs_degree (i : Fin 6) :
    deg (P.treeArcs o) (P.treeNames i) = if i.val < 4 then 1 else 3 :=
  (deg_ren P.treeNames_injective.injOn (SignedTree.support o i)).trans (SignedTree.degrees o i)

private theorem tree_sarc {s : Bool} {a b : Fin 6} (k : SArc (SignedTree.model o) s a b) :
    SArc (P.tree o) s (P.treeNames a) (P.treeNames b) := by
  apply SArc.mono Finset.subset_union_right
  cases s
  · exact map_mem_ren k
  · exact map_mem_ren k

theorem tree_read {f : ℕ → Fin 7} (hf : QMap (P.tree o) f) :
    QMap (del G X) f ∧ (SquareMasks.Strategy.tree 0 1 2 3 o).Realizes (f ∘ P.ends) := by
  obtain ⟨core,a,b,c,d⟩ := SignedTree.directions o
  exact ⟨hf.mono Finset.subset_union_left, f P.z, f P.w, hf.sarc (P.tree_sarc o core),
    hf.sarc (P.tree_sarc o a),hf.sarc (P.tree_sarc o b),hf.sarc (P.tree_sarc o c),hf.sarc (P.tree_sarc o d)⟩

set_option maxHeartbeats 900000 in
theorem tree_closure (h : C4C G) (sub : X ⊆ supp G) (large : 2 ≤ X.card)
    (room : X.card + 3 ≤ (supp G).card) (four : (cut G X).card = 4) :
    EdgeClosure G (P.tree o) (supp G \ X) P.z P.w := by
  let B := supp G \ X
  have noOverlap {a b : ℕ} (old : (a,b) ∈ del G X) :
      a ≠ P.z ∧ a ≠ P.w ∧ b ≠ P.z ∧ b ≠ P.w := by
    have atA := left_mem_supp (del_subset old)
    have atB := right_mem_supp (del_subset old)
    exact ⟨fun k => P.fresh_z (k ▸ atA),fun k => P.fresh_w (k ▸ atA),
      fun k => P.fresh_z (k ▸ atB),fun k => P.fresh_w (k ▸ atB)⟩
  have dis : Disjoint (del G X) (P.treeArcs o) := by
    refine Finset.disjoint_left.2 fun ⟨u,v⟩ old added => ?_
    have ⟨uz,uw,vz,vw⟩ := noOverlap old
    rcases P.tree_touches o added with k | k | k | k <;> contradiction
  have ori : Oriented (P.tree o) := by
    apply oriented_union.2
    refine ⟨h.oriented.del X, (SignedTree.oriented o).ren P.treeNames_injective.injOn, ?_⟩
    intro u v old added
    have ⟨uz,uw,vz,vw⟩ := noOverlap old
    rcases P.tree_touches o added with k | k | k | k <;> contradiction
  have named (i : Fin 4) : P.treeNames ⟨i.val,by have := i.isLt; omega⟩ = P.ends i := by
    fin_cases i <;> rfl
  have done (v : ℕ) : v ∈ insert P.z (insert P.w B) → deg (P.tree o) v = 3 := by
    intro hv
    rw [tree,deg_union dis]
    rcases Finset.mem_insert.1 hv with rfl | hv
    · have degZ := P.tree_arcs_degree o 4
      have fresh : P.z ∉ supp (del G X) := fun a => P.fresh_z (supp_mono del_subset a)
      rw [deg_eq_zero.2 fresh,zero_add]
      exact degZ
    rcases Finset.mem_insert.1 hv with rfl | old
    · have degW := P.tree_arcs_degree o 5
      have fresh : P.w ∉ supp (del G X) := fun a => P.fresh_w (supp_mono del_subset a)
      rw [deg_eq_zero.2 fresh,zero_add]
      exact degW
    have away := (Finset.mem_sdiff.1 old).2
    have degOld := deg_del h.oriented away
    rw [h.cubic v (Finset.mem_sdiff.1 old).1] at degOld
    by_cases port : v ∈ outerPorts G X
    · have covered := P.cover h sub large room four port
      have pick : ∃ i, P.ends i = v := by
        simp only [Finset.mem_insert,Finset.mem_singleton] at covered
        rcases covered with rfl | rfl | rfl | rfl
        · exact ⟨0,rfl⟩
        · exact ⟨1,rfl⟩
        · exact ⟨2,rfl⟩
        · exact ⟨3,rfl⟩
      obtain ⟨i,rfl⟩ := pick
      have dig := P.tree_arcs_degree o ⟨i.val,by have := i.isLt; omega⟩
      rw [named,ite_eq_left i.isLt] at dig
      obtain ⟨_,u,hu,nb⟩ := mem_outerPorts.1 port
      have pos := Finset.card_pos.2 (show (nbs G (P.ends i) ∩ X).Nonempty from
        ⟨u,Finset.mem_inter.2 ⟨mem_nbs.2 nb,hu⟩⟩)
      have cap := h.fourPole_degree sub large room four old
      omega
    · have none : nbs G v ∩ X = ∅ := Finset.eq_empty_iff_forall_notMem.2 fun u hu =>
        port (mem_outerPorts.2 ⟨away,u,(Finset.mem_inter.1 hu).2,mem_nbs.1 (Finset.mem_inter.1 hu).1⟩)
      have inactive : v ∉ supp (P.treeArcs o) := by
        intro hit
        obtain ⟨i,_,eq⟩ := Finset.mem_image.1 (supp_ren (g := P.treeNames) ▸ hit)
        have zi : P.z ≠ v := fun k => P.fresh_z (k ▸ (Finset.mem_sdiff.1 old).1)
        have wi : P.w ≠ v := fun k => P.fresh_w (k ▸ (Finset.mem_sdiff.1 old).1)
        have used (j : Fin 4) : P.ends j ≠ v := fun k => port (k ▸ mem_outerPorts.2 (P.outer j))
        fin_cases i <;> first | exact used _ eq | exact zi eq | exact wi eq
      rw [none,Finset.card_empty] at degOld
      rw [deg_eq_zero.2 inactive]
      omega
  have support : supp (P.tree o) = insert P.z (insert P.w B) := by
    refine Finset.Subset.antisymm ?_ fun v hv => deg_pos.1 (by rw [done v hv]; decide +kernel)
    rw [tree,supp_union]
    refine Finset.union_subset (fun v hv => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (supp_del hv))) ?_
    intro v hit
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.1 (supp_ren (g := P.treeNames) ▸ hit)
    have ordinary (j : Fin 4) : P.ends j ∈ insert P.z (insert P.w B) :=
      Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (P.outer j).mem_exterior)
    fin_cases i <;> first | exact ordinary _ | exact Finset.mem_insert_self .. |
      exact Finset.mem_insert_of_mem (Finset.mem_insert_self ..)
  have old_eq : inside (P.tree o) B = inside G B := by
    ext e
    constructor
    · intro he
      obtain ⟨arc,a,b⟩ := mem_inside.1 he
      rcases Finset.mem_union.1 arc with old | new
      · exact mem_inside.2 ⟨del_subset old,a,b⟩
      · have aG := (Finset.mem_sdiff.1 a).1
        have bG := (Finset.mem_sdiff.1 b).1
        rcases P.tree_touches o new with k | k | k | k <;>
          first | exact (P.fresh_z (k ▸ aG)).elim | exact (P.fresh_w (k ▸ aG)).elim |
            exact (P.fresh_z (k ▸ bG)).elim | exact (P.fresh_w (k ▸ bG)).elim
    · rintro he
      obtain ⟨arc,a,b⟩ := mem_inside.1 he
      exact mem_inside.2 ⟨Finset.mem_union_left _ (mem_del.2 ⟨arc,(Finset.mem_sdiff.1 a).2,
        (Finset.mem_sdiff.1 b).2⟩),a,b⟩
  exact ⟨ori,fun v hv => done v (support ▸ hv),support,old_eq,
    fun hz => P.fresh_z (Finset.mem_sdiff.1 hz).1,fun hw => P.fresh_w (Finset.mem_sdiff.1 hw).1,
    (P.tree_sarc o (SignedTree.directions o).1).nb⟩

end DoublePatch
end Seven
