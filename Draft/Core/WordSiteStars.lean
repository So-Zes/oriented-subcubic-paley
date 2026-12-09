module

public import Draft.Core.SelectedWordOrder

@[expose] public section

/-! # Exact physical stars along the selected path word

Indices belonging to the word give all its vertices. Consecutive
internal indices leave a single exterior contact, while either endpoint
has one neighbour in the word and two exterior contacts.
-/

namespace Seven.LegCut

open Finset PathWord

variable {G : ArcPin.ArcSet} {K : Finset ℕ} {u w : ℕ} {mid : List ℕ} {br : Option (ℕ × ℕ)}
  {legs : TreeLegs G K u w mid br} {girth : Girth5 G} (sel : (legs.runIndex girth).Selection)
local notation "I" => legs.runIndex girth
local notation "v" => atIndex sel

theorem extent_pos : 0<sel.extent := by
  cases sel with
  | full => change 0 < mid.length+1; omega
  | left e s =>
    have h := (I).ordered e s.member
    change 0<(I).hi e
    omega
  | right e s =>
    have h := (I).ordered e s.member
    have b := (I).bound e s.member
    change 0<(I).length-(I).lo e
    omega

theorem entry_inside {i : ℕ} (bound : i ≤ sel.extent) : v i ∈ sites sel := by
  rw [←nodes_sites sel,←entry_eq sel i bound]
  exact List.mem_toFinset.2 (List.getElem_mem ..)

theorem entry_pos (ctx : TreeContext G K) {i : ℕ} (hi : i ≤ sel.extent) : pos sel (v i)=i := by
  have on := ((mem_sites sel _).1 (entry_inside sel hi)).1
  obtain ⟨b,eq⟩ := pos_spec sel on
  exact (full_index sel ctx).distinct _ b _ (hi.trans sel.extent_le) eq

theorem inside_bound {z : ℕ} (hz : z ∈ sites sel) : pos sel z ≤ sel.extent := by
  obtain ⟨on,del⟩ := (mem_sites sel _).1 hz
  have size := List.idxOf_lt_length_of_mem on
  apply sel.rank_le_extent _ del
  change _ ≤ mid.length+1
  simp at size
  omega

theorem near_index (ctx : TreeContext G K) {i z : ℕ} (hi : i ≤ sel.extent) (hz : z ∈ sites sel)
    (edge : Nb G (v i) z) : i=pos sel z+1 ∨ pos sel z=i+1 := by
  obtain ⟨small,atZ⟩ := pos_spec sel ((mem_sites sel _).1 hz).1
  exact (full_index sel ctx).adjacent _ (hi.trans sel.extent_le) _ small (by rw [atZ]; exact edge)

theorem interior_star (ctx : TreeContext G K) {i : ℕ} (first : 0 < i) (last : i<sel.extent) :
    ∃ a, v i ∈ sites sel ∧ a ∉ sites sel ∧
      ∃ p q, Star G (v i) p q a ∧ p ∈ sites sel ∧ q ∈ sites sel := by
  have index := full_index sel ctx
  have bound := sel.extent_le
  have pred := (index.next (i-1) (by omega)).symm
  rw [show i-1+1=i by omega] at pred
  have succ := index.next i (by omega)
  have ne : v (i-1)≠v (i+1) := fun eq => by have h := index.distinct _ (by omega) _ (by omega) eq; omega
  obtain ⟨a,star⟩ := exists_star₂ ctx.oriented (ctx.cubic _ succ.left_mem) pred succ ne
  refine ⟨a,entry_inside sel last.le,?_,_,_,star,entry_inside sel (by omega),entry_inside sel (by omega)⟩
  intro ha
  obtain ⟨_,eq⟩ := pos_spec sel ((mem_sites sel _).1 ha).1
  rcases near_index sel ctx last.le ha star.nb₃ with l | r
  · exact star.ac (by rw [←show pos sel a=i-1 by omega]; exact eq)
  · exact star.bc (by rw [←r]; exact eq)

private theorem edge_star (ctx : TreeContext G K) {i j : ℕ} (hi : i ≤ sel.extent) (edge : Nb G (v i) (v j))
    (only : ∀ k ≤ sel.extent, i=k+1 ∨ k=i+1 → k=j) :
    ∃ a b, Star G (v i) (v j) a b ∧ a ∉ sites sel ∧ b ∉ sites sel := by
  obtain ⟨a,b,star⟩ := exists_star₁ ctx.oriented (ctx.cubic _ edge.left_mem) edge
  have no {z : ℕ} (near : Nb G (v i) z) (apart : v j≠z) : z ∉ sites sel := by
    intro hz
    have eq := only _ (inside_bound sel hz) (near_index sel ctx hi hz near)
    have named := (pos_spec sel ((mem_sites sel _).1 hz).1).2
    exact apart (eq ▸ named)
  exact ⟨a,b,star,no star.nb₂ star.ab,no star.nb₃ star.ac⟩

theorem endpoint_stars (ctx : TreeContext G K) :
    (∃ a b, Star G (v 0) (v 1) a b ∧ a ∉ sites sel ∧ b ∉ sites sel) ∧
    (∃ a b, Star G (v sel.extent) (v (sel.extent-1)) a b ∧ a ∉ sites sel ∧ b ∉ sites sel) := by
  have idx := full_index sel ctx
  have hi := sel.extent_le
  have positive := extent_pos sel
  have back := (idx.next (sel.extent-1) (by omega)).symm
  rw [show sel.extent-1+1=sel.extent by omega] at back
  exact ⟨edge_star sel ctx (Nat.zero_le _) (idx.next 0 (by omega)) (by intros; omega),
    edge_star sel ctx le_rfl back (by intros; omega)⟩

end Seven.LegCut
