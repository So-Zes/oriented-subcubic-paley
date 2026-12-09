module

public import Draft.Core.DrawCovariance
public import Draft.Core.WordHalves

@[expose] public section

/-! # Selecting the same physical colour from normalised and reflected fork fronts -/

namespace Seven.PathWord

open Finset

def ColourChange.reflectAt (r : Colour) : ColourChange where
  flip := true
  labels := ⟨fun x => r-x,fun x => r-x,fun x => sub_sub_cancel r x,fun x => sub_sub_cancel r x⟩
  law := by
    have reflect : ∀ (s : Bool) (a b z : Colour), incident (!s) (z-a) (z-b) ↔ incident s a b := by decide +kernel
    exact fun s a b => reflect s a b r

theorem ColourChange.reflect_sign (Y : ColourChange) (r : Colour) (s : Bool) :
    (Y.compose (.reflectAt r)).sign s=!(Y.sign s) := by cases h : Y.flip <;> simp [ColourChange.compose,ColourChange.reflectAt,ColourChange.sign,h]

theorem OpenWord.indexed_raw {W : OpenWord} {f : ℕ → Colour} {A : Finset ℕ} {L : ArcPin.ArcSet} {k a : ℕ}
    {U : OneOpen.Slot → Colours} {Y : ColourChange}
    (draw : (Y.word W).IndexedDraw (Y.labels ∘ f) A (Y.graph L) k a U) {j : OneOpen.Slot} {x : Colour}
    (atX : Y.labels x ∈ U j) (base : ℕ → Colour) (outside : ∀ z, z ∉ W.openArms → base z=f z)
    (member : Y.labels (base a)=OneOpen.arm j) :
    ∃ g : ℕ → Colour, (∀ z, z ∉ A → g z=base z) ∧ QMap L g ∧ x ∈ OpenWord.front (W.palette g) (segment W.path 0 k) univ := by
  obtain ⟨h,fix,links,reading⟩ := draw j (Y.labels x) atX (Y.labels ∘ base) (fun z hz => congrArg Y.labels (outside z hz)) member
  let g := Y.labels.symm ∘ h
  have chart : Y.labels ∘ g=h := by funext z; exact Y.labels.apply_symm_apply _
  exact ⟨g,fun z hz => (congrArg Y.labels.symm (fix z hz)).trans (Y.labels.symm_apply_apply _),
    (Y.qmap L g).1 (chart.symm ▸ links),(OpenWord.prefix_change Y W g k x).1 (chart.symm ▸ reading)⟩

theorem fork_anchors : ∀ (r : Colour) (j : OneOpen.Slot), paley 0 (OneOpen.arm j) ∧ paley (r-OneOpen.arm j) r := by
  decide +kernel

/-- A six-colour palette on each side meets every possible three-colour branch row. -/
theorem fork_six {P Q : Colours} (left : 6≤P.card) (right : 6≤Q.card) (s : Bool) (a : Colour) :
    ∃ x ∈ P, x ∈ Q ∧ incident s a x := by
  have p := inter_count P Q
  have q := inter_count (P∩Q) (row s a)
  rw [row_card] at q
  obtain ⟨x,h⟩ := card_pos.1 (by omega : 0<((P∩Q)∩row s a).card)
  obtain ⟨both,hx⟩ := mem_inter.1 h
  exact ⟨x,(mem_inter.1 both).1,(mem_inter.1 both).2,mem_row.1 hx⟩

end Seven.PathWord
