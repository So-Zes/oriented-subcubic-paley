module

public import Draft.Core.ForkRunPairs
public import Draft.Core.CapEffective

@[expose] public section

/-! # Identifying the fork charges with the effective pins of the reduction

A pin is the image of a unique physical move. Thus equality to the
forbidden set and every cardinal restriction used at a violating fork
transfer to precisely the set of physical contacts, including runs.
-/

namespace Seven.LegCut

open Finset InducedClusters

variable {G : ArcPin.ArcSet} {K : Finset ℕ} {u w : ℕ} {mid : List ℕ} {br : Option (ℕ × ℕ)}
    {legs : TreeLegs G K u w mid br} {girth : Girth5 G} {sel : (legs.runIndex girth).Selection}
variable (T : MoveCatalog G K (sites sel) (arms sel)) (ctx : TreeContext G K) (d : Subcubic G)
  (clean : NoGoodRun G K) (hK : K ⊆ supp G) (oH : Oriented T.family.graph) (dH : Subcubic T.family.graph)
  (same : SameSupport T.family.graph)
local notation "P" => reduction T ctx d clean hK oH dH same
local notation "A" => slots T ctx
local notation "U" i => T.family.effectiveOn (head sel) (cluster i) (cluster i)

theorem physical_effective (i : Index T.family.graph) :
    (U i).image (A).pin=(P).effective i := by
  classical
  ext p
  constructor
  · intro hp
    obtain ⟨m,hm,rfl⟩ := mem_image.1 hp
    obtain ⟨inF,inC,active⟩ := mem_filter.1 hm
    exact (P).mem_effective.2 ⟨(P).mem_onCluster.2 ⟨mem_image_of_mem _ inF,(m.pin_old _).symm ▸ inC⟩,active⟩
  · intro hp
    obtain ⟨inC,active⟩ := (P).mem_effective.1 hp
    obtain ⟨inP,old⟩ := (P).mem_onCluster.1 inC
    obtain ⟨m,hm,rfl⟩ := mem_image.1 inP
    exact mem_image_of_mem _ (mem_filter.2 ⟨hm,m.pin_old _ ▸ old,active⟩)

theorem physical_effective_card (i : Index T.family.graph) : (U i).card=((P).effective i).card := by
  classical
  rw [←physical_effective T ctx d clean hK oH dH same i]
  exact (card_image_of_injOn ((T.family.pin_inj (head sel)).mono (filter_subset ..))).symm

theorem forbidden_effective {i : Index T.family.graph} (full : (P).effective i ⊆ (P).forbidden) :
    (U i) ⊆ (A).forbidden sel.range := by
  classical
  intro m hm
  have pin : (A).pin m ∈ (P).effective i := physical_effective T ctx d clean hK oH dH same i ▸ mem_image_of_mem _ hm
  obtain ⟨t,ht,eq⟩ := mem_image.1 (full pin)
  have mem : m ∈ T.family.moves := (mem_filter.1 hm).1
  have same := (T.family.pin_inj (head sel)) (mem_filter.1 ht).1 mem eq
  exact same ▸ ht

theorem ordinary_zero {i : Index T.family.graph} (zero : (P).runCount=0) {m : LegMove} (hm : m ∈ (U i)) : m.first=m.last := by
  classical
  by_contra pair
  have inR : m ∈ ChargeSlots.runs T.family := mem_filter.2 ⟨(mem_filter.1 hm).1,pair⟩
  have count := card_pos.2 (show (ChargeSlots.runs T.family).Nonempty from ⟨m,inR⟩)
  change (ChargeSlots.runs T.family).card=0 at zero
  omega

theorem saturated_effective {i : Index T.family.graph} {D b : ℕ} (fork : (P).range=.fork D b)
    (barred : (P).effective i ⊆ (P).forbidden) (six : ((P).effective i).card+(P).runCount=6) :
    let R := ChargeSlots.runs T.family
    ((A).bin (U i) R b 0).card=2 ∧ ((A).bin (U i) R b 1).card=2 ∧ ((A).bin (U i) R b 2).card=1 ∧
      ((A).bin (U i) R b 3).card=1 ∧ 1<b ∧ b+1<D ∧ ∀ p q,
      Nb G p (atIndex sel (b-1)) → Nb G q (atIndex sel (b+1)) → dir G p (atIndex sel (b-1))=dir G q (atIndex sel (b+1)) := by
  have used := forbidden_effective T ctx d clean hK oH dH same barred
  rw [←physical_effective_card T ctx d clean hK oH dH same i] at six
  exact six_contacts T ctx d clean fork used Subset.rfl six

end Seven.LegCut
