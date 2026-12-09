module

public import Draft.Core.OpenMoveVariables
public import Draft.Core.WordSiteStars
public import Draft.Core.RunRoute

@[expose] public section

/-! # Separation and uniqueness of the two sites of every physical run -/

namespace Seven.LegCut

open Finset

variable {G : ArcPin.ArcSet} {K : Finset ℕ} {u w : ℕ} {mid : List ℕ} {br : Option (ℕ × ℕ)}
    {legs : TreeLegs G K u w mid br} {girth : Girth5 G} {sel : (legs.runIndex girth).Selection}
variable (T : MoveCatalog G K (sites sel) (arms sel)) (ctx : TreeContext G K) {ps : List ArcPin} (C : T.family.Choices ps)
local notation "I" => legs.runIndex girth
local notation "v" => atIndex sel

noncomputable def lowSite (sel : (I).Selection) (m : LegMove) := min (pos sel m.firstSite) (pos sel m.lastSite)
noncomputable def highSite (sel : (I).Selection) (m : LegMove) := max (pos sel m.firstSite) (pos sel m.lastSite)

theorem site_order (sel : (I).Selection) (m : LegMove) :
    (pos sel m.firstSite=lowSite sel m ∧ pos sel m.lastSite=highSite sel m) ∨
    (pos sel m.firstSite=highSite sel m ∧ pos sel m.lastSite=lowSite sel m) := by
  unfold lowSite highSite
  omega

include ctx in
theorem separated_indices {m : LegMove} (h : m ∈ C.openRuns) : lowSite sel m+2≤highSite sel m := by
  obtain ⟨hm,pair,_⟩ := mem_filter.1 h
  obtain ⟨_,onF,onL⟩ := T.names _ hm
  obtain ⟨_,xAt⟩ := pos_spec sel ((mem_sites sel _).1 onF).1
  obtain ⟨_,yAt⟩ := pos_spec sel ((mem_sites sel _).1 onL).1
  obtain ⟨run,_,_⟩ := (T.family.valid _ hm).shape.resolve_left (fun bad => pair bad.1)
  have firstBound := (inside_bound sel onF).trans sel.extent_le
  have lastBound := (inside_bound sel onL).trans sel.extent_le
  have distinct : pos sel m.firstSite≠pos sel m.lastSite := by
    intro eq
    exact run.different_sites girth (xAt.symm.trans ((congrArg (atIndex sel) eq).trans yAt))
  have apart := run.separated_sites girth
  have step {i j : ℕ} (hi : i<(I).length) (eq : i+1=j) : Nb G (v i) (v j) := eq ▸ (full_index sel ctx).next i hi
  have notUp : pos sel m.firstSite+1≠pos sel m.lastSite := fun eq => apart (xAt ▸ yAt ▸ step (by omega) eq)
  have notDown : pos sel m.lastSite+1≠pos sel m.firstSite := fun eq => apart (xAt ▸ yAt ▸ (step (by omega) eq).symm)
  unfold lowSite highSite
  omega

include ctx in
theorem one_incident_run {m n : LegMove} (hm : m ∈ T.family.moves) (hn : n ∈ T.family.moves)
    {i : ℕ} (lo : 0 < i) (hi : i<(I).length)
    (hitM : pos sel m.firstSite=i ∨ pos sel m.lastSite=i) (hitN : pos sel n.firstSite=i ∨ pos sel n.lastSite=i) :
    m=n := by
  have one {p : LegMove} (hp : p ∈ T.family.moves) (hit : pos sel p.firstSite=i ∨ pos sel p.lastSite=i) :
      ∃ a ∈ p.arms, a ∈ siteArms G (arms sel) (v i) := by
    rcases hit with eq | eq
    · exact ⟨p.first,p.kept_arm true,eq ▸ (kept_at T hp true).1⟩
    · exact ⟨p.last,p.kept_arm false,eq ▸ (kept_at T hp false).1⟩
  obtain ⟨a,ma,atM⟩ := one hm hitM
  obtain ⟨b,nb,atN⟩ := one hn hitN
  have eq := card_le_one.1 (one_slot sel ctx lo hi) a atM b atN
  exact T.family.private_arms m hm n hn a ma (eq.symm ▸ nb)

end Seven.LegCut
