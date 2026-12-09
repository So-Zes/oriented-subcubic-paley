module

public import Draft.Core.ChargePins
public import Draft.Core.LegBudget
public import Draft.Core.LegCutRoute
public import Draft.Core.InducedClusters

@[expose] public section

/-! # The clustered reduction on the actual deleted path

Its exterior is obtained by removing the selected sites and arms and
inserting the physical reverse shore arcs. The reserved tree vertex
survives neither the initial reduction nor any choice of elementary pins.
-/

namespace Seven.LegCut

open Finset InducedClusters

variable {G : ArcPin.ArcSet} {K : Finset ℕ} {u w : ℕ} {mid : List ℕ} {branch : Option (ℕ × ℕ)}
    {legs : TreeLegs G K u w mid branch} {girth : Girth5 G}

local notation "P" => legs.runIndex girth

noncomputable def reserve (sel : (P).Selection) := Classical.choose (sites_inhabited sel)

theorem reserve_in (sel : (P).Selection) : reserve sel ∈ sites sel := Classical.choose_spec (sites_inhabited sel)

theorem strict {sel : (P).Selection} (C : MoveCatalog G K (sites sel) (arms sel)) (hK : K ⊆ supp G) :
    (supp C.family.graph).card < (supp G).card := by
  have present := hK ((zone sel).sites (reserve_in sel))
  exact (card_le_card (C.family.reserve (mem_union_left _ (reserve_in sel)))).trans_lt (card_erase_lt_of_mem present)

/-- The data for the separated pin selection, evaluated on the chosen physical move family. -/
noncomputable def reduction {sel : (P).Selection} (C : MoveCatalog G K (sites sel) (arms sel))
    (ctx : TreeContext G K) (d : Subcubic G) (clean : NoGoodRun G K) (hK : K ⊆ supp G)
    (oH : Oriented C.family.graph) (dH : Subcubic C.family.graph) (same : SameSupport C.family.graph) :
    PathReduction G (shores C.family.graph).card := by
  let F := C.family
  let S := slots C ctx
  refine { H := F.graph
           oriented := oH
           subcubic := dH
           reserve := reserve sel
           reserve_mem := hK ((zone sel).sites (reserve_in sel))
           old_sites := F.reserve (mem_union_left _ (reserve_in sel))
           cluster := cluster
           cluster_sub := subset
           disjoint := disjoint same
           covers := fun _ s h => covered s h
           elements := S.elements
           fresh := ?_
           arm_sites := ?_
           one_old := fun _ hp _ hq eq => congrArg ArcPin.old (S.pin_same hp hq eq)
           forbidden := S.forbiddenPins sel.range
           runs := S.runPins
           runCount := (ChargeSlots.runs F).card
           runs_le := S.run_count.le
           range := sel.range
           budget := ?_
           position := S.position
           slots := fun _ hp => S.allows hp
           unique_slot := S.unique_position (fun _ allowed => interior C allowed) }
  · intro p hp
    obtain ⟨m,hm,rfl⟩ := S.source hp
    exact (F.pin_sites hm _).2.2
  · intro p hp
    obtain ⟨m,hm,rfl⟩ := S.source hp
    have remote : m.first ∉ K ∧ m.last ∉ K := by
      rcases (F.valid m hm).shape with ⟨eq,_,_,out,_⟩ | ⟨run,_,_⟩
      · exact ⟨out,eq ▸ out⟩
      · exact ⟨run.leftOut,run.rightOut⟩
    have avoid : (S.pin m).middle ∉ K := by
      have inArms := m.pin_arm (S.keep m)
      rcases mem_insert.1 inArms with eq | eq
      · exact eq.symm ▸ remote.1
      · exact (mem_singleton.1 eq).symm ▸ remote.2
    exact mem_erase.2 ⟨fun eq => avoid (eq.symm ▸ (zone sel).sites (reserve_in sel)),(F.pin_sites hm _).2.1⟩
  · rw [S.forbidden_card]
    exact physical_budget C ctx d clean

end Seven.LegCut
