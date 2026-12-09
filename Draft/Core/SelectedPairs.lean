module

public import Draft.Core.LegCut

@[expose] public section

/-!
# Each paired move of the cut is one of the selected runs

The endpoints of an ordinary-prefix run have their unique actual owners
in that prefix. A run sharing a removed arm with the distinguished run
is the distinguished run itself. This proves orientation of the precise
selected graph, including truncation and duplicate shore arcs.
-/

namespace Seven.LegCut

open Finset

variable {G : ArcPin.ArcSet} {K : Finset ℕ} {u w : ℕ} {mid : List ℕ} {branch : Option (ℕ × ℕ)}
  {legs : TreeLegs G K u w mid branch} {girth : Girth5 G}

local notation "N" => u :: (mid ++ [w])
local notation "P" => legs.runIndex girth

theorem whole_zone (legs : TreeLegs G K u w mid branch) : ArmZone G K (N).toFinset (legArms G K N) :=
  ⟨fun z hz => legs.route.inside z (List.mem_toFinset.1 hz),fun _ h => (mem_legArms.1 h).1,
    fun a h => by obtain ⟨z,hz,edge⟩ := (mem_legArms.1 h).2; exact ⟨z,List.mem_toFinset.2 hz,edge⟩⟩

theorem selected_pair (sel : (P).Selection) (ctx : TreeContext G K) (d : Subcubic G) (clean : NoGoodRun G K)
    {e : ℕ × ℕ} (inPair : e ∈ ArmZone.pairs G (arms sel)) : sel.marked e := by
  obtain ⟨arc,ah,bh⟩ := mem_filter.1 inPair
  have a := (mem_arms sel _).1 ah
  have b := (mem_arms sel _).1 bh
  have visible : e ∈ legPairs G K N := mem_filter.2 ⟨arc,a.1,b.1⟩
  have run := legs.route.physical_pair visible
  obtain ⟨only₁,only₂⟩ := run.only_sites clean ctx.oriented d ctx.tree
  have place {z : ℕ} (hz : z ∈ arms sel) (atEnd : z=e.1 ∨ z=e.2)
      (unique : ∀ x ∈ K, Nb G z x → x=armOwner G N z) :
      sel.baseSite (armPosition G N z) ∨ sel.anchor=some e := by
    rcases ((mem_arms sel z).1 hz).2 with ⟨x,hx,base,edge⟩ | ⟨f,anchor,used⟩
    · left
      change sel.baseSite ((N).idxOf (armOwner G N z))
      rw [←unique x (legs.route.inside _ hx) edge]
      exact base
    · have support := (sel.anchor_spec anchor).1
      have same := (whole_zone legs).pair_same ctx d clean (show e ∈ ArmZone.pairs G (legArms G K N) from visible)
        (show f ∈ ArmZone.pairs G (legArms G K N) from support) (by grind)
      have identical : f=e := same.symm
      exact Or.inr (identical ▸ anchor)
  have left := place ah (Or.inl rfl) only₁
  have right := place bh (Or.inr rfl) only₂
  refine ⟨visible,?_⟩
  cases sel with
  | full => trivial
  | left anchor spec =>
    change e=anchor ∨ (P).hi e<(P).lo anchor
    rcases left with x | h
    · rcases right with y | h
      · exact Or.inr (max_lt x y)
      · exact Or.inl (Option.some.inj h).symm
    · exact Or.inl (Option.some.inj h).symm
  | right anchor spec =>
    change e=anchor ∨ (P).hi anchor<(P).lo e
    rcases left with x | h
    · rcases right with y | h
      · exact Or.inr (lt_min x y)
      · exact Or.inl (Option.some.inj h).symm
    · exact Or.inl (Option.some.inj h).symm


end Seven.LegCut
