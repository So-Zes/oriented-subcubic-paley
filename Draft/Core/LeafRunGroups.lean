module

public import Draft.Core.RunSitePositions
public import Draft.Core.SpanningFrame

@[expose] public section

/-! # The physical moves and shared contacts at either leaf -/

namespace Seven.LegCut

open Finset PathWord

variable {G : ArcPin.ArcSet} {K : Finset ℕ} {u w : ℕ} {mid : List ℕ} {br : Option (ℕ × ℕ)}
    {legs : TreeLegs G K u w mid br} {girth : Girth5 G} {sel : (legs.runIndex girth).Selection}
variable (T : MoveCatalog G K (sites sel) (arms sel)) (ctx : TreeContext G K) (d : Subcubic G)
    (clean : NoGoodRun G K) {ps : List ArcPin} (C : T.family.Choices ps)
local notation "v" => atIndex sel
local notation "V" => sites sel

include ctx d clean in
theorem run_incidence {i z : ℕ} (on : i ≤ sel.extent) {m : LegMove} (run : m ∈ C.openRuns)
    (arm : z ∈ m.arms) (near : Nb G z (v i)) : i=lowSite sel m ∨ i=highSite sel m := by
  obtain ⟨h,pair,_⟩ := mem_filter.1 run
  obtain ⟨arcs,_,_⟩ := (T.family.valid _ h).shape.resolve_left (fun single => pair single.1)
  obtain ⟨onlyF,onlyL⟩ := arcs.only_sites clean ctx.oriented d ctx.tree
  have onK := (zone sel).sites (entry_inside sel on)
  have back := (entry_pos sel ctx on).symm
  have either : i=pos sel m.firstSite ∨ i=pos sel m.lastSite := by
    have atArm : z=m.first ∨ z=m.last := by simpa only [LegMove.arms,mem_insert,mem_singleton] using arm
    rcases atArm with rfl | rfl
    · exact Or.inl (back.trans (congrArg (pos sel) (onlyF _ onK near)))
    · exact Or.inr (back.trans (congrArg (pos sel) (onlyL _ onK near)))
  rcases site_order sel m with ⟨x,y⟩ | ⟨x,y⟩ <;> rcases either with a | a
  exacts [Or.inl (a.trans x),Or.inr (a.trans y),Or.inr (a.trans x),Or.inl (a.trans y)]

include ctx d clean in
theorem shared_incidence {n : ℕ} (failure : CoreFailure n G) (S : Stmt.ObstructionTheorem) (ends : ShortAfterErase)
    {i a : ℕ} (on : i ≤ sel.extent) (arm : a ∈ C.sharedVariables) (near : Nb G a (v i)) : i=0 ∨ i=sel.extent := by
  obtain ⟨_,_,_,_,left,right,_,_,_⟩ := shared_ports (T:=T) (ctx:=ctx) (d:=d) (clean:=clean) (C:=C) failure S ends arm
  have bound := sel.extent_le
  have pos := extent_pos sel
  have ident {h j : ℕ} (h₁ : h ≤ sel.extent) (h₂ : j ≤ sel.extent) (eq : v h=v j) : h=j :=
    (full_index sel ctx).distinct _ (h₁.trans bound) _ (h₂.trans bound) eq
  have no : v 0≠v sel.extent := fun eq => (Nat.ne_of_lt pos) (ident (Nat.zero_le _) le_rfl eq)
  have outside := (zone sel).outside _ (mem_sdiff.1 (mem_sdiff.1 arm).1).1
  have two := (failure.double_arm S ends girth ctx.tree outside ((zone sel).sites (entry_inside sel (Nat.zero_le _)))
    ((zone sel).sites (entry_inside sel le_rfl)) no left.nb right.nb).2.2.2
  exact ((two _ ((zone sel).sites (entry_inside sel on))).1 near).imp
    (ident on (Nat.zero_le _)) (ident on le_rfl)

include ctx in
theorem incident_capacity {i : ℕ} (hi : i ≤ sel.extent) {M : Finset LegMove} (subset : M ⊆ C.openRuns)
    (touch : ∀ m ∈ M, pos sel m.firstSite=i ∨ pos sel m.lastSite=i)
    (also : ∀ D ∈ C.sharedVariables, Nb G D (v i)) : M.card+C.sharedVariables.card≤2 := by
  classical
  let chooseArm (m : LegMove) := decide (pos sel m.firstSite=i)
  let φ (m : LegMove) := m.keep (chooseArm m)
  have below {m : LegMove} (hm : m ∈ M) : m ∈ T.family.moves := (mem_filter.1 (subset hm)).1
  have named (m : LegMove) (hm : m ∈ M) : φ m ∈ siteArms G (arms sel) (v i) := by
    by_cases f : pos sel m.firstSite=i
    · have atI := (kept_at T (below hm) true).1
      change m.first ∈ siteArms G (arms sel) (v (pos sel m.firstSite)) at atI
      simpa only [φ,chooseArm,f,decide_true,LegMove.keep,ite_true] using f ▸ atI
    · have last := (touch m hm).resolve_left f
      have atI := (kept_at T (below hm) false).1
      change m.last ∈ siteArms G (arms sel) (v (pos sel m.lastSite)) at atI
      simpa only [φ,chooseArm,decide_eq_false f,LegMove.keep,Bool.false_eq_true,ite_false] using last ▸ atI
  have inj : Set.InjOn φ ↑M := (T.family.keep_inj chooseArm).mono (fun _ hm => below hm)
  have disjoint : Disjoint (M.image φ) C.sharedVariables := disjoint_left.2 (by
    rintro a ha shared
    obtain ⟨m,hm,rfl⟩ := mem_image.1 ha
    exact (mem_sdiff.1 shared).2 (mem_biUnion.2 ⟨m,subset hm,m.kept_arm _⟩))
  have covered : M.image φ∪C.sharedVariables ⊆ siteArms G (arms sel) (v i) := by
    intro a ha
    rcases mem_union.1 ha with run | shared
    · obtain ⟨m,hm,rfl⟩ := mem_image.1 run
      exact named m hm
    · exact mem_filter.2 ⟨(mem_sdiff.1 (mem_sdiff.1 shared).1).1,(also _ shared).symm⟩
  have count := (card_le_card covered).trans (two_slots sel ctx (hi.trans sel.extent_le))
  rwa [card_union_of_disjoint disjoint,card_image_of_injOn inj] at count

def earlyArms (M : Finset LegMove) := M.biUnion LegMove.arms
def earlyLinks (M : Finset LegMove) := M.biUnion chainLinks

theorem early_clear {m : LegMove} (hm : m ∈ C.openRuns) :
    Disjoint m.arms (earlyArms (C.openRuns.erase m)) := by
  apply disjoint_left.2
  intro z zm other
  obtain ⟨e,he,hz⟩ := mem_biUnion.1 other
  obtain ⟨ne,he'⟩ := mem_erase.1 he
  exact ne (T.family.private_arms e (mem_filter.1 he').1 m (mem_filter.1 hm).1 z hz zm)

theorem early_in {M : Finset LegMove} (hs : M ⊆ C.openRuns) : earlyArms M ⊆ C.openVariables := by
  rintro z h
  obtain ⟨e,he,hz⟩ := mem_biUnion.1 h
  obtain ⟨member,pair,mode⟩ := mem_filter.1 (hs he)
  exact C.unconverted T member pair mode hz

end Seven.LegCut
