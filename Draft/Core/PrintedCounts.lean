module

public import Draft.Core.PrintedPuncture
public import Draft.Core.ForkEffective

@[expose] public section

/-! # Counts of physical run and effective elementary-gate arcs

Every numbered run comes from a paired physical move. Its old arc
uniquely determines that move on an induced obstruction cluster. Every
numbered useful puncture injects into the set of effective physical pins.
-/

namespace Seven.GateCore.Printing

open Finset GateTable PairTable InducedClusters

variable {G : ArcPin.ArcSet} {K X : Finset ℕ} {F : MoveFamily G K X} {i : Index F.graph}
    (A : Printing (cluster i))
local notation "state" => mode F A.name

noncomputable def runMoves (F : MoveFamily G K X) (C : ArcPin.ArcSet) :=
  (ChargeSlots.runs F).filter fun m => m.old ∈ C

theorem useful_card (keep : LegMove → Bool) :
    (goodKeys A.kind state).card≤(F.effectiveOn keep (cluster i) (cluster i)).card := by
  classical
  let good := goodKeys A.kind state
  let actual := F.effectiveOn keep (cluster i) (cluster i)
  have inj : Set.InjOn A.key ↑good := fun _ he _ hf eq =>
    A.key_inj (mem_filter.1 he).1 (mem_filter.1 hf).1 eq
  have incl : good.image A.key ⊆ actual.image LegMove.old := by
    intro z hz
    obtain ⟨e,he,rfl⟩ := mem_image.1 hz
    obtain ⟨m,hm,eq⟩ := A.active_move keep he
    exact mem_image.2 ⟨m,hm,eq⟩
  exact calc
    good.card = (good.image A.key).card := (card_image_of_injOn inj).symm
    _ ≤ (actual.image LegMove.old).card := card_le_card incl
    _ ≤ actual.card := card_image_le

theorem run_image (o : Oriented G) (d : Subcubic G) (legal : Oriented F.graph) :
    (runKeys A.kind state).image A.key=(runMoves F (cluster i)).image LegMove.old := by
  classical
  ext z
  constructor
  · intro hz
    obtain ⟨e,he,rfl⟩ := mem_image.1 hz
    obtain ⟨listed,paired⟩ := mem_filter.1 he
    cases on : F.atEdge (A.name e.1,A.name e.2) with
    | none => simp [mode,on] at paired
    | some m =>
      obtain ⟨hm,eq⟩ := F.atEdge_some on
      have key : m.old=A.key e := eq
      have different : m.first≠m.last := fun s => by simp [mode,on,s] at paired
      exact mem_image.2 ⟨m,mem_filter.2 ⟨mem_filter.2 ⟨hm,different⟩,key.symm ▸ A.key_mem listed⟩,key⟩
  · intro hz
    obtain ⟨m,hm,rfl⟩ := mem_image.1 hz
    obtain ⟨run,used⟩ := mem_filter.1 hm
    obtain ⟨member,diff⟩ := mem_filter.1 run
    obtain ⟨e,he,eq⟩ := A.key_surj used
    have chosen : F.atEdge (A.key e)=some m := eq.symm ▸ chosen_move F o d legal member used
    change F.atEdge (A.name e.1,A.name e.2)=some m at chosen
    exact mem_image.2 ⟨e,mem_filter.2 ⟨he,by simp [mode,chosen,diff]⟩,eq⟩

theorem paired_card (o : Oriented G) (d : Subcubic G) (legal : Oriented F.graph) :
    (runKeys A.kind state).card=(runMoves F (cluster i)).card := by
  classical
  have left : Set.InjOn A.key ↑(runKeys A.kind state) := fun _ hx _ hy eq =>
    A.key_inj (mem_filter.1 hx).1 (mem_filter.1 hy).1 eq
  have right : Set.InjOn LegMove.old ↑(runMoves F (cluster i)) := by
    intro m hm n hn eq
    exact F.unique_cluster_move (mem_filter.1 (mem_filter.1 hm).1).1 (mem_filter.1 (mem_filter.1 hn).1).1
      eq o d legal (mem_filter.1 hm).2
  rw [←card_image_of_injOn left,A.run_image o d legal,card_image_of_injOn right]

end Seven.GateCore.Printing

namespace Seven.LegCut

open Finset GateCore InducedClusters

variable {G : ArcPin.ArcSet} {K : Finset ℕ} {u w : ℕ} {mid : List ℕ} {br : Option (ℕ × ℕ)}
    {legs : TreeLegs G K u w mid br} {girth : Girth5 G} {sel : (legs.runIndex girth).Selection}
variable (T : MoveCatalog G K (sites sel) (arms sel)) (ctx : TreeContext G K) (d : Subcubic G)
    (clean : NoGoodRun G K) (hK : K ⊆ supp G) (legal : Oriented T.family.graph) (dH : Subcubic T.family.graph)
    (same : SameSupport T.family.graph)
local notation "R" => reduction T ctx d clean hK legal dH same
local notation "B" => slots T ctx

theorem physical_run_image (i : Index T.family.graph) :
    (Printing.runMoves T.family (cluster i)).image (B).pin=(R).onCluster i ∩ (R).runs := by
  classical
  ext p
  constructor
  · intro hp
    obtain ⟨m,hm,rfl⟩ := mem_image.1 hp
    obtain ⟨run,used⟩ := mem_filter.1 hm
    have member : m ∈ T.family.moves := (mem_filter.1 run).1
    have old : ((B).pin m).old=m.old := m.pin_old _
    exact mem_inter.2 ⟨(R).mem_onCluster.2 ⟨mem_image_of_mem _ member,old.symm ▸ used⟩,mem_image_of_mem _ run⟩
  · intro hp
    obtain ⟨present,run⟩ := mem_inter.1 hp
    obtain ⟨m,hm,rfl⟩ := mem_image.1 run
    have used : ((B).pin m).old ∈ cluster i := ((R).mem_onCluster.1 present).2
    have old : ((B).pin m).old=m.old := m.pin_old _
    exact mem_image_of_mem _ (mem_filter.2 ⟨hm,old ▸ used⟩)

theorem printed_counts (i : Index T.family.graph) (A : Printing (cluster i)) :
    let state := GateTable.mode T.family A.name
    (runKeys A.kind state).card=((R).onCluster i ∩ (R).runs).card ∧
      (goodKeys A.kind state).card≤((R).effective i).card := by
  classical
  have image := physical_run_image T ctx d clean hK legal dH same i
  have pinInj : Set.InjOn (B).pin ↑(Printing.runMoves T.family (cluster i)) :=
    (T.family.pin_inj (head sel)).mono (fun _ hm => (mem_filter.1 (mem_filter.1 hm).1).1)
  refine ⟨?_,?_⟩
  · rw [A.paired_card ctx.oriented d legal,←image,card_image_of_injOn pinInj]
  · exact (A.useful_card (head sel)).trans_eq (physical_effective_card T ctx d clean hK legal dH same i)

end Seven.LegCut
