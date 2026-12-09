module

public import Draft.Core.MarkTable
public import Draft.Core.MarkGeometry
public import Draft.Core.RunLift

@[expose] public section

/-!
# Reading the three-mark certificate in an arbitrary subdivision

The unused slots in a model may be identified. Only genuine subdivision
vertices need fresh names, and the injection is restricted to active old
vertices and those used subdivision slots.
-/

namespace Seven
namespace MarkTable
open PairTable RunTable

variable {V : Type*} [DecidableEq V]

theorem girth_of_neighbours {W : Type*} {B : Finset (V × V)} {G : Finset (W × W)}
    (girth : Girth5 G) (k : V → W) (inj : Set.InjOn k ↑(supp B))
    (nb : ∀ ⦃i j⦄, Nb B i j → Nb G (k i) (k j)) : Girth5 B := by
  constructor
  · intro a b c ab bc ac
    exact girth.three _ _ _ (nb ab) (nb bc) (nb ac)
  · intro a b c d ne nf ab bc cd da
    exact girth.four _ _ _ _ (fun eq => ne (inj ab.left_mem cd.left_mem eq))
      (fun eq => nf (inj ab.right_mem cd.right_mem eq)) (nb ab) (nb bc) (nb cd) (nb da)

omit [DecidableEq V] in
/-- Every arc traversed in a finite subdivision has active names at both
ends and is represented by an actual adjacency. -/
theorem expand_arcs {l ms : List Edge} {B : Finset (V × V)}
    (g : Fin 8 → V) (z : Fin 4 → V) (sub : ms.Sublist l)
    (old_edges : ∀ p ∈ old l ms, Nb B (g p.1) (g p.2))
    (new_edges : ∀ (j : Fin 4) (p : Edge), ms[j.val]? = some p →
      Nb B (g p.1) (z j) ∧ Nb B (z j) (g p.2)) {e : LiftEdge} (he : e ∈ MarkTable.expand l ms) :
    let active : Slot → Prop := Sum.elim (fun i => i ∈ supp l.toFinset) (fun j => j.val < ms.length)
    active e.1 ∧ active e.2 ∧ Nb B (Sum.elim g z e.1) (Sum.elim g z e.2) := by
  rcases List.mem_append.1 he with oldArc | subdiv
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 oldArc
    have h := List.mem_toFinset.2 (List.mem_filter.1 hp).1
    exact ⟨fst_mem_supp h,snd_mem_supp h,old_edges p hp⟩
  · obtain ⟨j, _, hj⟩ := List.mem_flatMap.1 subdiv
    obtain ⟨p, hp, edge⟩ := List.mem_flatMap.1 hj
    have at_j := Option.mem_toList.1 hp
    obtain ⟨bound, val⟩ := List.getElem?_eq_some_iff.1 at_j
    have mem : p ∈ l.toFinset := List.mem_toFinset.2 (sub.subset (val ▸ List.getElem_mem bound))
    have pair := new_edges j p at_j
    rcases List.mem_cons.1 edge with rfl | last
    · exact ⟨fst_mem_supp mem,bound,pair.1⟩
    · obtain rfl := List.mem_singleton.1 last
      exact ⟨bound,snd_mem_supp mem,pair.2⟩

omit [DecidableEq V] in
theorem expand_geometry {l ms : List Edge} {B : Finset (V × V)}
    (g : Fin 8 → V) (z : Fin 4 → V) (sub : ms.Sublist l)
    (ig : Set.InjOn g ↑(supp l.toFinset)) (iz : Set.InjOn z {j | j.val < ms.length})
    (apart : ∀ i ∈ supp l.toFinset, ∀ j : Fin 4, j.val < ms.length → g i ≠ z j)
    (old_edges : ∀ p ∈ old l ms, Nb B (g p.1) (g p.2))
    (new_edges : ∀ (j : Fin 4) (p : Edge), ms[j.val]? = some p →
      Nb B (g p.1) (z j) ∧ Nb B (z j) (g p.2)) :
    (Girth5 B → Girth5 (MarkTable.expand l ms).toFinset) ∧
      (NoSharedPentagon B → NoSharedPentagon (MarkTable.expand l ms).toFinset) := by
  let k : Slot → V := Sum.elim g z
  let active : Slot → Prop := Sum.elim (fun i => i ∈ supp l.toFinset) (fun j => j.val < ms.length)
  have arc {e : LiftEdge} (he : e ∈ MarkTable.expand l ms) :
      active e.1 ∧ active e.2 ∧ Nb B (k e.1) (k e.2) := expand_arcs g z sub old_edges new_edges he
  have edge {i j : Slot} (p : Nb (MarkTable.expand l ms).toFinset i j) :
      active i ∧ active j ∧ Nb B (k i) (k j) := by
    rcases p with p | p
    · exact arc (List.mem_toFinset.1 p)
    · obtain ⟨hj,hi,n⟩ := arc (List.mem_toFinset.1 p)
      exact ⟨hi,hj,n.symm⟩
  have used {i : Slot} (h : i ∈ supp (MarkTable.expand l ms).toFinset) : active i := by
    obtain ⟨_,p⟩ := mem_supp.1 h
    exact (edge p).1
  have inj : Set.InjOn k ↑(supp (MarkTable.expand l ms).toFinset) := by
    intro i hi j hj eq
    have ai := used hi
    have aj := used hj
    cases i with
    | inl i => cases j with
      | inl j => exact congrArg Sum.inl (ig ai aj eq)
      | inr j => exact False.elim (apart i ai j aj eq)
    | inr i => cases j with
      | inl j => exact False.elim (apart j aj i ai eq.symm)
      | inr j => exact congrArg Sum.inr (iz ai aj eq)
  exact ⟨fun h => girth_of_neighbours h k inj (fun {_ _} p => (edge p).2.2),
    fun h => h.pull k inj (fun {_ _} p => (edge p).2.2)⟩

end MarkTable
end Seven
