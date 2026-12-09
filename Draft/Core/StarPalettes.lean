module

public import Draft.Core.PaletteSources

@[expose] public section

/-!
# Word palettes from the local cubic stars

At a path site the only non-path neighbours are the third arm, or the
two arms of a leaf. Membership in the residual mark family decides
whether its palette is a five-colour mark or a signed neighbourhood of
one retained or open physical label.
-/

namespace Seven.PathWord.MarkedArms

open Finset

variable {G H : ArcPin.ArcSet} {V A : Finset ℕ} (M : MarkedArms G H V A)
    (path : List (ℕ × Bool)) (last : ℕ) (O : Finset ℕ) (R : ArcPin.ArcSet)

local notation "W" => M.physicalWord path last O R

/-- A local slot after the selected pin operations. -/
def contact (f : ℕ → Colour) (v a : ℕ) : Colours :=
  if a ∈ A then M.palette f a else row (dir G a v) (f a)

theorem owner_of_site {v a : ℕ} (site : v ∈ V) (arm : a ∈ A) (near : Nb G a v) : M.owner a = v := by
  have used := M.arm_eq.symm ▸ arm
  rcases ((M.star a arm).nb v).1 near with eq | eq | eq
  · exact eq.symm
  · exact (M.family.left_out _ used (eq ▸ mem_union_left A site)).elim
  · exact (M.family.right_out _ used (eq ▸ mem_union_left A site)).elim

theorem palette_neighbours (o : Oriented G) (f : ℕ → Colour) {v : ℕ} (site : v ∈ V) {x : Colour} :
    x ∈ (W).palette f v ↔ ∀ a, a ∉ V → Nb G a v → x ∈ M.contact f v a := by
  rw [M.palette_iff path last O R f site]
  constructor
  · intro ⟨marked,fixed⟩ a away near
    by_cases arm : a ∈ A
    · rw [contact,ite_eq_left arm]
      exact marked a arm (M.owner_of_site site arm near)
    · have vFree : v ∉ A := disjoint_left.1 M.apart site
      rw [contact,ite_eq_right arm]
      exact mem_row.2 (fixed a away _ (sarc_del.2 ⟨sarc_dir near,arm,vFree⟩))
  · intro all
    refine ⟨?_,?_⟩
    · intro a arm owner
      have atSite := (M.star a arm).nb₁
      have off : a ∉ V := fun h => disjoint_left.1 M.apart h arm
      simpa [contact,arm] using all a off (owner ▸ atSite)
    · intro a away s edge
      obtain ⟨orig,notArm,_⟩ := sarc_del.1 edge
      have near := all a away orig.nb
      rw [contact,ite_eq_right notArm] at near
      exact (orig.eq_dir o).symm ▸ mem_row.1 near

/-- Interior site, including a retained branch or an endpoint of a run. -/
theorem one_slot (o : Oriented G) (f : ℕ → Colour) {v i j a : ℕ} (site : v ∈ V) (star : Star G v i j a)
    (left : i ∈ V) (right : j ∈ V) (outside : a ∉ V) : (W).palette f v = M.contact f v a := by
  ext x
  rw [M.palette_neighbours path last O R o f site]
  refine ⟨fun all => all a outside star.nb₃.symm,?_⟩
  intro hit b away nb
  rcases (star.nb b).1 nb.symm with lo | hi | eq
  exacts [(away (lo.symm ▸ left)).elim,(away (hi.symm ▸ right)).elim,eq.symm ▸ hit]

/-- Leaf or terminal site with two labelled or marked exterior contacts. -/
theorem two_slots (o : Oriented G) (f : ℕ → Colour) {v i a b : ℕ} (site : v ∈ V) (star : Star G v i a b)
    (pathNb : i ∈ V) (outA : a ∉ V) (outB : b ∉ V) :
    (W).palette f v = M.contact f v a ∩ M.contact f v b := by
  ext x
  rw [M.palette_neighbours path last O R o f site,mem_inter]
  refine ⟨fun all => ⟨all a outA star.nb₂.symm,all b outB star.nb₃.symm⟩,?_⟩
  rintro ⟨ca,cb⟩ w away near
  rcases (star.nb w).1 near.symm with lo | eq | eq
  exacts [(away (lo.symm ▸ pathNb)).elim,eq.symm ▸ ca,eq.symm ▸ cb]

theorem mark_stable {f g : ℕ → Colour} (same : ∀ z ∈ supp H, g z = f z) {a : ℕ} (arm : a ∈ A) (v : ℕ) :
    M.contact g v a = M.palette f a := by rw [contact,ite_eq_left arm,M.unchanged_palette same arm]

theorem fixed_stable {f g : ℕ → Colour} {O : Finset ℕ} (same : ∀ z, z ∉ O → g z = f z)
    {a : ℕ} (notMark : a ∉ A) (retained : a ∉ O) (v : ℕ) :
    M.contact g v a = row (dir G a v) (f a) := by rw [contact,ite_eq_right notMark,same a retained]

end Seven.PathWord.MarkedArms
