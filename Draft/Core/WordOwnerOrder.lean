module

public import Draft.Core.MovePlacement
public import Draft.Core.OpenOwners
public import Draft.Core.SelectedWordSigns

@[expose] public section

/-! # Actual positions of the free variables in the selected word

An unconverted run has the selected physical owner indices. A shared
arm touches the two ends and can occur only when the word reaches the
far leaf. Girth permits at most one such shared arm.
-/

namespace Seven.LegCut

open Finset PathWord

variable {G : ArcPin.ArcSet} {K : Finset ℕ} {u w : ℕ} {mid : List ℕ} {br : Option (ℕ × ℕ)}
    {legs : TreeLegs G K u w mid br} {girth : Girth5 G} {sel : (legs.runIndex girth).Selection}
variable (T : MoveCatalog G K (sites sel) (arms sel)) (ctx : TreeContext G K)
local notation "N" => u :: (mid ++ [w])
local notation "I" => legs.runIndex girth
local notation "v" => atIndex sel

include ctx in
theorem leaf_indices : (v 0=u ∧ v (I).length=w) ∨ (v 0=w ∧ v (I).length=u) := by
  obtain ⟨_,left,right,_⟩ := legs.route.index ctx.oriented ctx.cubic
  have size : (I).length=mid.length+1 := rfl
  cases sel with
  | full | left => exact Or.inl ⟨left,right⟩
  | right => exact Or.inr ⟨by simpa only [atIndex,RunIndex.Selection.rank,Nat.sub_zero,size] using right,
      by simpa only [atIndex,RunIndex.Selection.rank,Nat.sub_self] using left⟩

theorem pos_le_end {x : ℕ} (hx : x ∈ sites sel) : pos sel x ≤ sel.extent := by
  obtain ⟨on,del⟩ := (mem_sites sel _).1 hx
  apply sel.rank_le_extent _ del
  have bound := List.idxOf_lt_length_of_mem on
  change _ ≤ mid.length+1
  simp at bound
  omega

include ctx in
theorem shared_ends {n : ℕ} (h : CoreFailure n G) (s : Stmt.ObstructionTheorem) (robust : ShortAfterErase)
    {a x y : ℕ} (arm : a ∈ arms sel) (hx : x ∈ sites sel) (hy : y ∈ sites sel) (ne : x≠y)
    (first : Nb G a x) (last : Nb G a y) : sel.extent=(I).length ∧ Nb G a (v 0) ∧ Nb G a (v sel.extent) := by
  obtain ⟨whole,_,_⟩ := mem_legArms.1 ((mem_arms sel a).1 arm).1
  have ends := legs.shared_at_endpoints h s robust girth ctx.tree whole ((mem_sites sel _).1 hx).1 ((mem_sites sel _).1 hy).1 ne first last
  have used : u ∈ sites sel ∧ w ∈ sites sel := by
    rcases ends with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    exacts [⟨hx,hy⟩,⟨hy,hx⟩]
  have touched : Nb G a u ∧ Nb G a w := by
    rcases ends with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    exacts [⟨first,last⟩,⟨last,first⟩]
  have cap (z : ℕ) (hz : z ∈ sites sel) (far : v (I).length=z) : sel.extent=(I).length := by
    have atZ := pos_spec sel ((mem_sites sel _).1 hz).1
    have eq := (full_index sel ctx).distinct _ atZ.1 _ le_rfl (atZ.2.trans far.symm)
    exact le_antisymm sel.extent_le (eq ▸ pos_le_end hz)
  rcases leaf_indices (sel:=sel) ctx with ⟨left,right⟩ | ⟨left,right⟩
  · have eq := cap w used.2 right
    exact ⟨eq,left.symm ▸ touched.1,eq.symm ▸ right.symm ▸ touched.2⟩
  · have eq := cap u used.1 right
    exact ⟨eq,left.symm ▸ touched.2,eq.symm ▸ right.symm ▸ touched.1⟩

include ctx in
theorem open_owner_order {n : ℕ} (h : CoreFailure n G) (s : Stmt.ObstructionTheorem) (robust : ShortAfterErase)
    (d : Subcubic G) (clean : NoGoodRun G K) {ps : List ArcPin} (c : T.family.Choices ps) {a : ℕ} (open' : a ∈ c.openVariables) :
    (∃ m ∈ T.family.moves, c.mode m=none ∧ m.first≠m.last ∧ a ∈ m.arms ∧
      RunShape sel.range (min ((nodes sel).idxOf m.firstSite) ((nodes sel).idxOf m.lastSite))
        (max ((nodes sel).idxOf m.firstSite) ((nodes sel).idxOf m.lastSite))) ∨
    (sel.extent=(I).length ∧ Nb G a (v 0) ∧ Nb G a (v sel.extent)) := by
  rcases c.open_shape T (zone sel) open' with ⟨m,hm,none,pair,hit⟩ | ⟨x,hx,y,hy,ne,ax,ay⟩
  · left
    refine ⟨m,hm,none,pair,hit,?_⟩
    obtain ⟨_,m1,m2⟩ := T.names m hm
    rw [idx_in_word sel ctx m1,idx_in_word sel ctx m2]
    exact run_shape T ctx d clean hm pair
  · exact Or.inr (shared_ends ctx h s robust (mem_sdiff.1 open').1 hx hy ne ax ay)

include ctx in
theorem unique_shared {a c : ℕ} (positive : 0<sel.extent) (a₁ : Nb G a (v 0)) (a₂ : Nb G a (v sel.extent))
    (c₁ : Nb G c (v 0)) (c₂ : Nb G c (v sel.extent)) : a=c := by
  apply shared_arm_unique girth _ a₁ a₂ c₁ c₂
  intro eq
  have impossible := (full_index sel ctx).distinct 0 (Nat.zero_le _) sel.extent sel.extent_le eq
  omega

end Seven.LegCut
