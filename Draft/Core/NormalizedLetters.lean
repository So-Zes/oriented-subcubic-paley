module

public import Draft.Core.ChoicePalettes
public import Draft.Core.OneOpenMasks
public import Draft.Core.WordNormalization

@[expose] public section

/-! # Reading actual marked and fixed contacts after a change of colours

The same numeric letter works for every admissible assignment of the
open variables. A mark reads its five exterior colours; a fixed contact
reads the changed label at its physical vertex.
-/

namespace Seven.PathWord.ColourChange

open Finset

theorem sign_not (Y : ColourChange) (s : Bool) : Y.sign (!s)=!(Y.sign s) := by
  cases h : Y.flip <;> simp [sign,h]

theorem palette_map (Y : ColourChange) (W : OpenWord) (g : ℕ → Colour) (v : ℕ) :
    (Y.word W).palette g v=(W.palette (Y.labels.symm ∘ g) v).map Y.labels.toEmbedding := by
  have back : Y.labels ∘ (Y.labels.symm ∘ g)=g := by funext x; exact Y.labels.apply_symm_apply _
  ext x
  obtain ⟨z,rfl⟩ := Y.labels.surjective x
  have read := Y.palette W (Y.labels.symm ∘ g) v z
  rw [back] at read
  constructor
  · intro h
    exact mem_map.2 ⟨z,read.1 h,rfl⟩
  · intro h
    obtain ⟨y,hy,eq⟩ := mem_map.1 h
    exact read.2 ((Y.labels.injective eq) ▸ hy)

theorem row_map (Y : ColourChange) (s : Bool) (a : Colour) :
    (row s a).map Y.labels.toEmbedding=row (Y.sign s) (Y.labels a) := by
  ext x
  obtain ⟨z,rfl⟩ := Y.labels.surjective x
  constructor
  · intro h
    obtain ⟨y,edge,eq⟩ := mem_map.1 h
    obtain rfl := Y.labels.injective eq
    exact mem_row.2 ((Y.law s a _).2 (mem_row.1 edge))
  · intro edge
    exact mem_map.2 ⟨z,mem_row.2 ((Y.law s a z).1 (mem_row.1 edge)),rfl⟩

end Seven.PathWord.ColourChange

namespace Seven.MoveFamily.Choices

open Finset PathWord
open scoped Classical

variable {G : ArcPin.ArcSet} {K V A : Finset ℕ} {T : MoveCatalog G K V A} {ps : List ArcPin}
    (C : T.family.Choices ps) (zone : ArmZone G K V A) (o : Oriented G) {xs : List ℕ} {last : ℕ}
local notation "M" => C.marked zone o
local notation "W" => C.word zone o xs last

noncomputable def changedContact (Y : ColourChange) (f g : ℕ → Colour) (v a : ℕ) : Colours :=
  if a ∈ C.arms then ((M).palette f a).map Y.labels.toEmbedding else row (Y.sign (dir G a v)) (g a)

theorem change_contact (Y : ColourChange) (f g : ℕ → Colour)
    (agree : ∀ w, w ∉ C.openVariables → g w=Y.labels (f w)) (v a : ℕ) :
    ((M).contact (Y.labels.symm ∘ g) v a).map Y.labels.toEmbedding=C.changedContact zone o Y f g v a := by
  have before (x : ℕ) (avoid : x ∉ C.openVariables) : (Y.labels.symm ∘ g) x=f x := by
    rw [Function.comp_apply,agree x avoid,Y.labels.symm_apply_apply]
  by_cases marked : a ∈ C.arms
  · simp only [MarkedArms.contact,changedContact,ite_eq_left marked,C.open_unchanged zone o before marked]
  · simp only [MarkedArms.contact,changedContact,ite_eq_right marked,Y.row_map,Function.comp_apply,Equiv.apply_symm_apply]

theorem changed_inner (Y : ColourChange) (f g : ℕ → Colour)
    (agree : ∀ w, w ∉ C.openVariables → g w=Y.labels (f w)) {v a : ℕ} (here : Interior G V v a) :
    (Y.word W).palette g v=C.changedContact zone o Y f g v a := by
  rw [Y.palette_map,C.inner_palette zone o here]
  exact C.change_contact zone o Y f g agree _ _

theorem changed_leaf (Y : ColourChange) (f g : ℕ → Colour)
    (agree : ∀ w, w ∉ C.openVariables → g w=Y.labels (f w)) {v i a b : ℕ} (on : v ∈ V) (star : Star G v i a b)
    (path : i ∈ V) (off₁ : a ∉ V) (off₂ : b ∉ V) :
    (Y.word W).palette g v=C.changedContact zone o Y f g v a ∩ C.changedContact zone o Y f g v b := by
  rw [Y.palette_map]
  change (((M).physicalWord _ _ _ _).palette _ v).map _=_
  rw [(M).two_slots _ _ _ _ o _ on star path off₁ off₂,map_inter,
    C.change_contact zone o Y f g agree,C.change_contact zone o Y f g agree]

theorem normalized_letter (Y : ColourChange) (f : ℕ → Colour) (required : QMap C.conditions f)
    {v a : ℕ} (here : Interior G V v a) (fixed : a ∉ C.openVariables) :
    ∃ l : OneOpen.Letter, OneOpen.pinned l=decide (a ∉ C.arms) ∧
      ∀ g : ℕ → Colour, (∀ w, w ∉ C.openVariables → g w=Y.labels (f w)) →
      (Y.word W).palette g v=CleanWindow.view (OneOpen.palette (Y.sign (dir G a v)) l) := by
  by_cases marked : a ∈ C.arms
  · let pal := ((M).palette f a).map Y.labels.toEmbedding
    have five : pal.card=5 := by rw [show pal.card=((M).palette f a).card from card_map _,C.mark_five zone o required marked]
    obtain ⟨j,read⟩ := CleanWindow.mark_code pal five
    let l : OneOpen.Letter := ⟨j.val,by omega⟩
    have low : l.val<21 := j.isLt
    refine ⟨l,by simp [OneOpen.pinned,marked,show ¬21≤l.val by omega],?_⟩
    intro g agree
    rw [C.changed_inner zone o Y f g agree here]
    simp only [changedContact,ite_eq_left marked,OneOpen.palette,dite_eq_left low]
    exact read.symm
  · let c := Y.labels (f a)
    let l : OneOpen.Letter := ⟨21+c.val,by omega⟩
    have high : 21≤l.val := Nat.le_add_right _ _
    refine ⟨l,by simp [OneOpen.pinned,marked,high],?_⟩
    intro g agree
    rw [C.changed_inner zone o Y f g agree here]
    simp only [changedContact,ite_eq_right marked,agree a fixed,OneOpen.palette,dite_eq_right (not_lt_of_ge high)]
    have recovers : (⟨l.val-21,by omega⟩ : Colour)=c := by ext; dsimp [l]; omega
    rw [recovers]
    ext z
    simp only [CleanWindow.mem_view,OneOpen.bit_neighbourhood,mem_row,c]

end Seven.MoveFamily.Choices
