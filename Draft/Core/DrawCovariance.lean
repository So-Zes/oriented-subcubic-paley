module

public import Draft.Core.WordIntervals
public import Draft.Core.WordNormalization
public import Draft.Core.OneOpenMasks

@[expose] public section

/-! # Independent arm assignments on a prefix under a change of colours -/

namespace Seven.PathWord.OpenWord

open Finset

def PrefixDraw (W : OpenWord) (f : ℕ → Colour) (A : Finset ℕ) (L : ArcPin.ArcSet) (k : ℕ) (U : Colours) : Prop :=
  ∀ x ∈ U, ∀ base : ℕ → Colour, (∀ z, z ∉ W.openArms → base z=f z) →
    ∃ g : ℕ → Colour, (∀ z, z ∉ A → g z=base z) ∧ QMap L g ∧
      x ∈ front (W.palette g) (segment W.path 0 k) univ

theorem prefix_change (Y : ColourChange) (W : OpenWord) (g : ℕ → Colour) (k : ℕ) (x : Colour) :
    Y.labels x ∈ front ((Y.word W).palette (Y.labels ∘ g)) (segment (Y.word W).path 0 k) univ ↔
    x ∈ front (W.palette g) (segment W.path 0 k) univ := by
  have front' := Y.fronts (Y.palette W g) (segment W.path 0 k) univ univ (by simp) x
  simpa only [segment,Nat.sub_zero,List.drop_zero,ColourChange.word,List.map_take] using front'

theorem covariant (Y : ColourChange) (W : OpenWord) (f : ℕ → Colour) (A : Finset ℕ) (L : ArcPin.ArcSet)
    (k : ℕ) (U : Colours) :
    (Y.word W).PrefixDraw (Y.labels ∘ f) A (Y.graph L) k (U.map Y.labels.toEmbedding) ↔ W.PrefixDraw f A L k U := by
  have inv (g : ℕ → Colour) : Y.labels ∘ (Y.labels.symm ∘ g)=g := by
    funext v
    exact Y.labels.apply_symm_apply _
  constructor
  · intro draw x hx b good
    have bGood (w : ℕ) (hw : w ∉ W.openArms) : (Y.labels ∘ b) w=(Y.labels ∘ f) w := congrArg Y.labels (good w hw)
    obtain ⟨g,same,arcs,reach⟩ := draw (Y.labels x) (mem_map_of_mem _ hx) (Y.labels ∘ b) bGood
    let h := Y.labels.symm ∘ g
    have hg : Y.labels ∘ h=g := inv g
    refine ⟨h,?_,(Y.qmap L h).1 (hg.symm ▸ arcs),(prefix_change Y W h k x).1 (hg.symm ▸ reach)⟩
    intro z hz
    exact (congrArg Y.labels.symm (same z hz)).trans (Y.labels.symm_apply_apply _)
  · rintro draw y hy b good
    obtain ⟨x,hx,rfl⟩ := mem_map.1 hy
    let b' := Y.labels.symm ∘ b
    have base (w : ℕ) (hw : w ∉ W.openArms) : b' w=f w :=
      (congrArg Y.labels.symm (good w hw)).trans (Y.labels.symm_apply_apply _)
    obtain ⟨g,same,arcs,reach⟩ := draw x hx b' base
    refine ⟨Y.labels ∘ g,?_,(Y.qmap L g).2 arcs,(prefix_change Y W g k x).2 reach⟩
    intro z hz
    exact (congrArg Y.labels (same z hz)).trans (Y.labels.apply_symm_apply _)

theorem local_six {Y : ColourChange} {W : OpenWord} {f : ℕ → Colour} {A : Finset ℕ}
    {L : ArcPin.ArcSet} {k : ℕ} {U : Colours} (width : 6≤U.card)
    (draw : (Y.word W).PrefixDraw (Y.labels ∘ f) A (Y.graph L) k U) :
    ∃ V : Colours, 6≤V.card ∧ W.PrefixDraw f A L k V := by
  let V := U.map Y.labels.symm.toEmbedding
  have recovers : V.map Y.labels.toEmbedding=U := by ext; simp [V]
  exact ⟨V,by simpa only [V,card_map] using width,(covariant Y W f A L k V).1 (recovers.symm ▸ draw)⟩

def IndexedDraw (W : OpenWord) (f : ℕ → Colour) (A : Finset ℕ) (L : ArcPin.ArcSet) (k a : ℕ)
    (U : OneOpen.Slot → Colours) : Prop :=
  ∀ j x, x ∈ U j → ∀ base : ℕ → Colour, (∀ z, z ∉ W.openArms → base z=f z) → base a=OneOpen.arm j →
    ∃ g : ℕ → Colour, (∀ z, z ∉ A → g z=base z) ∧ QMap L g ∧
      x ∈ front (W.palette g) (segment W.path 0 k) univ

end Seven.PathWord.OpenWord
