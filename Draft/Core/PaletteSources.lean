module

public import Draft.Core.OpenExtraction

@[expose] public section

/-!
# Reading an actual path palette at a named site

The extracted word has one constraint for each ordinary arm owned at
the site, and one signed constraint for every crossing edge whose arm
was retained or left open. The reverse shore of an ordinary arm fixes
both of its exterior labels independently of all open-arm assignments.
-/

namespace Seven.PathWord

open Finset

namespace MarkedArms

variable {G H : ArcPin.ArcSet} {V A : Finset ℕ} (M : MarkedArms G H V A)

private theorem fixed_forward {v b : ℕ} {s : Bool} (hit : (v,WordContact.fixed b s) ∈ fixedContacts G V A) :
    v ∈ V ∧ b ∉ V ∧ SArc (del G A) s b v := by
  rcases mem_union.1 hit with pos | neg
  · obtain ⟨⟨x,y⟩,cut,eq⟩ := mem_image.1 pos
    cases eq
    obtain ⟨arc,site,off⟩ := mem_filter.1 cut
    exact ⟨site,off,sarc_false.2 arc⟩
  · obtain ⟨⟨x,y⟩,cut,eq⟩ := mem_image.1 neg
    cases eq
    obtain ⟨arc,off,site⟩ := mem_filter.1 cut
    exact ⟨site,off,sarc_true.2 arc⟩

theorem fixed_iff {v b : ℕ} {s : Bool} :
    (v,WordContact.fixed b s) ∈ M.physicalContacts ↔ v ∈ V ∧ b ∉ V ∧ SArc (del G A) s b v := by
  constructor
  · intro hc
    rcases mem_union.1 hc with marked | fixed
    · obtain ⟨_,_,eq⟩ := mem_image.1 marked
      exact nomatch (Prod.mk.inj eq).2
    · exact fixed_forward fixed
  · rintro ⟨site,off,arc⟩
    apply mem_union_right
    cases s with
    | false => exact mem_union_left _ (mem_image_of_mem _ (mem_filter.2 ⟨sarc_false.1 arc,site,off⟩))
    | true => exact mem_union_right _ (mem_image_of_mem _ (mem_filter.2 ⟨sarc_true.1 arc,off,site⟩))

theorem marked_iff {v q r : ℕ} {s : Bool} :
    (v,WordContact.marked q r s) ∈ M.physicalContacts ↔
    ∃ a ∈ A, M.owner a = v ∧ M.family.left a = q ∧ M.family.right a = r ∧ dir G a (M.owner a) = s := by
  constructor
  · intro hc
    rcases mem_union.1 hc with mark | fixed
    · obtain ⟨a,ha,eq⟩ := mem_image.1 mark
      cases eq
      exact ⟨a,ha,rfl,rfl,rfl,rfl⟩
    · rcases mem_union.1 fixed with pos | neg
      · obtain ⟨_,_,eq⟩ := mem_image.1 pos
        exact nomatch (Prod.mk.inj eq).2
      · obtain ⟨_,_,eq⟩ := mem_image.1 neg
        exact nomatch (Prod.mk.inj eq).2
  · rintro ⟨a,ha,rfl,rfl,rfl,rfl⟩
    exact mem_union_left _ (mem_image_of_mem _ ha)

/-- Exact description of the palette for an arbitrary physical open word. -/
theorem palette_iff (path : List (ℕ × Bool)) (last : ℕ) (O : Finset ℕ) (R : ArcPin.ArcSet)
    (f : ℕ → Colour) {v : ℕ} (site : v ∈ V) {x : Colour} :
    x ∈ (M.physicalWord path last O R).palette f v ↔
      (∀ a ∈ A, M.owner a = v → x ∈ M.palette f a) ∧
      (∀ b, b ∉ V → ∀ s, SArc (del G A) s b v → incident s (f b) x) := by
  constructor
  · intro ok
    have test := (mem_filter.1 ok).2
    refine ⟨fun a ha eq => ?_,fun b off s nb => ?_⟩
    · exact test _ (M.marked_iff.2 ⟨a,ha,rfl,rfl,rfl,rfl⟩) eq
    · exact mem_row.1 (test _ (M.fixed_iff.2 ⟨site,off,nb⟩) rfl)
  · rintro ⟨marked,other⟩
    apply mem_filter.2 ⟨mem_univ _,?_⟩
    rintro ⟨w,c⟩ hit same
    change w=v at same
    subst w
    cases c with
    | marked q r s =>
      obtain ⟨a,ha,owner,rfl,rfl,rfl⟩ := M.marked_iff.1 hit
      exact marked a ha owner
    | fixed b s =>
      obtain ⟨_,off,arc⟩ := M.fixed_iff.1 hit
      exact mem_row.2 (other b off s arc)

theorem unchanged_palette {f g : ℕ → Colour} (same : ∀ w ∈ supp H, g w = f w) {a : ℕ} (arm : a ∈ A) :
    M.palette g a = M.palette f a := by
  have rev := M.reversed a arm
  have left := same (M.family.left a) (snd_mem_supp rev)
  have right := same (M.family.right a) (fst_mem_supp rev)
  simp only [palette,left,right]

end MarkedArms
end Seven.PathWord
