module

public import Draft.Core.ForkSlots
public import Draft.Core.ForkTypes
public import Draft.Core.ChargePins

@[expose] public section

/-! # Four actual boundary positions of the fork gate

The bins account for any chosen forbidden marks and paired arms. A
full six charges forces two at each leaf and a single at each of the
two different, equally typed neighbours of the branch. Five charges
force one doubled leaf, or both doubled leaves.
-/

namespace Seven.LegCut

open Finset

variable {G : ArcPin.ArcSet} {K : Finset ℕ} {u w : ℕ} {mid : List ℕ} {br : Option (ℕ × ℕ)}
    {legs : TreeLegs G K u w mid br} {girth : Girth5 G} {sel : (legs.runIndex girth).Selection}
variable (C : MoveCatalog G K (sites sel) (arms sel)) (ctx : TreeContext G K)
local notation "I" => legs.runIndex girth
local notation "S" => slots C ctx

theorem spare_leaf (d : Subcubic G) (clean : NoGoodRun G K) {D b : ℕ} (range : sel.range=.fork D b)
    {m : LegMove} (hm : m ∈ ChargeSlots.runs C.family) : (S).spare m=0 ∨ (S).spare m=(I).length := by
  obtain ⟨len,_,_,_⟩ := fork_indices range
  subst D
  have shape := run_shape C ctx d clean (mem_filter.1 hm).1 (mem_filter.1 hm).2
  rw [range] at shape
  change spare sel m=0 ∨ spare sel m=(I).length
  rw [(places sel m).2]
  rcases shape with ⟨zero,_⟩ | ⟨l,finish⟩ | ⟨zero,_⟩
  · exact Or.inl (by rw [ite_eq_left zero,zero])
  · exact Or.inr (by rw [ite_eq_right (by omega),finish])
  · exact Or.inl (by rw [ite_eq_left zero,zero])

theorem fork_occupancy (d : Subcubic G) (clean : NoGoodRun G K) {D b : ℕ} (range : sel.range=.fork D b)
    {U R : Finset LegMove} (chosen : U ⊆ (S).forbidden sel.range) (run : R ⊆ ChargeSlots.runs C.family) :
    ((S).bin U R b 0).card+((S).bin U R b 1).card+((S).bin U R b 2).card+((S).bin U R b 3).card=U.card+R.card := by
  classical
  obtain ⟨len,lo,hi,_⟩ := fork_indices range
  subst D
  apply (S).occupancy (chosen.trans (filter_subset ..)) run lo hi _ (fun _ h => spare_leaf C ctx d clean range (run h))
  intro m hm
  obtain ⟨member,bar⟩ := mem_filter.1 (chosen hm)
  exact fork_forbidden C ctx range member bar

theorem six_contacts (d : Subcubic G) (clean : NoGoodRun G K) {D b : ℕ} (range : sel.range=.fork D b)
    {U R : Finset LegMove} (chosen : U ⊆ (S).forbidden sel.range) (run : R ⊆ ChargeSlots.runs C.family)
    (full : U.card+R.card=6) :
    ((S).bin U R b 0).card=2 ∧ ((S).bin U R b 1).card=2 ∧ ((S).bin U R b 2).card=1 ∧ ((S).bin U R b 3).card=1 ∧
      1<b ∧ b+1<D ∧ ∀ p q, Nb G p (atIndex sel (b-1)) → Nb G q (atIndex sel (b+1)) →
        dir G p (atIndex sel (b-1))=dir G q (atIndex sel (b+1)) := by
  classical
  obtain ⟨len,_,_,_⟩ := fork_indices range
  subst D
  obtain ⟨a,c,e,f,lo,hi⟩ := (S).saturated (chosen.trans (filter_subset ..)) run ((fork_occupancy C ctx d clean range chosen run).trans full)
  exact ⟨a,c,e,f,lo,hi,fun _ _ p q => (full_index sel ctx).across_branch ctx.oriented lo hi p q⟩

theorem five_contacts (d : Subcubic G) (clean : NoGoodRun G K) {D b : ℕ} (range : sel.range=.fork D b)
    {U R : Finset LegMove} (chosen : U ⊆ (S).forbidden sel.range) (run : R ⊆ ChargeSlots.runs C.family)
    (five : U.card+R.card=5) :
    (((S).bin U R b 0).card=2 ∧ ((S).bin U R b 1).card=2 ∧ ((S).bin U R b 2).card+((S).bin U R b 3).card=1) ∨
      (((S).bin U R b 0).card+((S).bin U R b 1).card=3 ∧ ((S).bin U R b 2).card=1 ∧ ((S).bin U R b 3).card=1) := by
  classical
  have count := (fork_occupancy C ctx d clean range chosen run).trans five
  have moves : U ⊆ C.family.moves := chosen.trans (filter_subset ..)
  have first : ((S).bin U R b 0).card≤2 := (S).bin_capacity moves run b 0
  have last : ((S).bin U R b 1).card≤2 := (S).bin_capacity moves run b 1
  have before : ((S).bin U R b 2).card≤1 := (S).bin_capacity moves run b 2
  have after : ((S).bin U R b 3).card≤1 := (S).bin_capacity moves run b 3
  omega

end Seven.LegCut
