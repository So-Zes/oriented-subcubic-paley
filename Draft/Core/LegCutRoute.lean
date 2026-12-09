module

public import Draft.Core.LegCut

@[expose] public section

/-! # The ordered route removed by the selected reduction

A left cut keeps a prefix of the original order. A right cut keeps the
corresponding suffix and reverses it so index zero is its active leaf.
Both lists contain exactly the vertices deleted from the tree.
-/

namespace Seven.LegCut

variable {G : ArcPin.ArcSet} {K : Finset ℕ} {u w : ℕ} {mid : List ℕ} {branch : Option (ℕ × ℕ)}
    {legs : TreeLegs G K u w mid branch} {girth : Girth5 G}
local notation "N" => u :: (mid ++ [w])
local notation "P" => legs.runIndex girth

noncomputable def nodes (sel : (P).Selection) : List ℕ := match sel with
  | .full _ => N
  | .left e _ => (N).take ((P).hi e+1)
  | .right e _ => ((N).drop ((P).lo e)).reverse

private theorem drop_iff {ns : List ℕ} (nd : ns.Nodup) {v : ℕ} (hv : v ∈ ns) (k : ℕ) :
    v ∈ ns.drop k ↔ k ≤ ns.idxOf v := by
  rw [List.mem_drop_iff_getElem]
  constructor
  · rintro ⟨j,bound,eq⟩
    rw [←eq,nd.idxOf_getElem]
    omega
  · intro bound
    have small := List.idxOf_lt_length_of_mem hv
    refine ⟨ns.idxOf v-k,by omega,?_⟩
    simpa only [Nat.add_sub_of_le bound] using (List.getElem_idxOf small)

theorem nodes_sites (sel : (P).Selection) : (nodes sel).toFinset = sites sel := by
  ext z
  rw [List.mem_toFinset,mem_sites]
  cases sel with
  | full => simp [nodes,RunIndex.Selection.deleteSite]
  | left e spec =>
    change z ∈ (N).take ((P).hi e+1) ↔ z ∈ N ∧ (N).idxOf z ≤ (P).hi e
    by_cases hz : z ∈ N
    · simpa only [hz,true_and,Nat.lt_succ_iff] using
        (List.mem_take_iff_idxOf_lt (n := (P).hi e+1) hz)
    · exact ⟨fun h => False.elim (hz ((List.take_prefix _ _).subset h)),fun h => False.elim (hz h.1)⟩
  | right e spec =>
    change z ∈ ((N).drop ((P).lo e)).reverse ↔ z ∈ N ∧ (P).lo e ≤ (N).idxOf z
    rw [List.mem_reverse]
    by_cases hz : z ∈ N
    · simpa only [hz,true_and] using drop_iff legs.route.distinct hz ((P).lo e)
    · exact ⟨fun h => False.elim (hz ((List.drop_suffix _ _).subset h)),fun h => False.elim (hz h.1)⟩

theorem node_route (sel : (P).Selection) (ctx : TreeContext G K) : TreeRoute G K (nodes sel) := by
  cases sel with
  | full => exact legs.route
  | left => exact ctx.infix legs.route (List.take_prefix _ _).isInfix
  | right => exact (ctx.infix legs.route (List.drop_suffix _ _).isInfix).reverse

theorem nodes_ne_nil (sel : (P).Selection) : nodes sel ≠ [] := by
  have size : (N).length = (P).length+1 := by change _ = (mid.length+1)+1; simp
  cases sel with
  | full => simp [nodes]
  | left e spec => simp [nodes]
  | right e spec =>
    have bound := ((P).ordered e spec.member).le.trans ((P).bound e spec.member)
    intro nil
    have len := congrArg List.length nil
    simp only [nodes,List.length_reverse,List.length_drop,List.length_nil] at len
    omega

theorem route_witness (sel : (P).Selection) (ctx : TreeContext G K) :
    ∃ xs last, TreeRoute G K (xs ++ [last]) ∧ (xs ++ [last]).toFinset = sites sel := by
  let v := (nodes sel).getLast (nodes_ne_nil sel)
  have split : (nodes sel).dropLast ++ [v] = nodes sel := List.dropLast_append_getLast (nodes_ne_nil sel)
  exact ⟨_,v,split.symm ▸ node_route sel ctx,by rw [split,nodes_sites]⟩

theorem sites_inhabited (sel : (P).Selection) : (sites sel).Nonempty := by
  rw [←nodes_sites]
  exact ⟨_,List.mem_toFinset.2 (List.getLast_mem (nodes_ne_nil sel))⟩

end Seven.LegCut
