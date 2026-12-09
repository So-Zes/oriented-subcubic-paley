module

public import Draft.Parts.Basic

@[expose] public section

/-!
# Members of the list under injective maps

The image of an arc set under a map of the vertices, `mapA φ A`.  If `φ` is injective on the vertices of `A`,
the image of a forcing set is a forcing set (`Forces.ofInj`) and the image of a member of the list is a member
of the list (`Obstruction.ofInj`).  The finite tables prove members of the list on numbers and carry them to any
type of vertices with this.
-/
namespace Seven

section MapA
variable {V W : Type*} [DecidableEq V] [DecidableEq W]

/-- the image of an arc set under a map of the vertices -/
def mapA (φ : V → W) (A : Finset (V × V)) : Finset (W × W) := A.image fun e => (φ e.1, φ e.2)

private theorem supp_mapA (φ : V → W) (A : Finset (V × V)) : supp (mapA φ A) = (supp A).image φ := by
  simp only [supp, mapA, Finset.image_union, Finset.image_image]
  rfl

private theorem mapA_union (φ : V → W) (A B : Finset (V × V)) : mapA φ (A ∪ B) = mapA φ A ∪ mapA φ B :=
  Finset.image_union _ _

private theorem mapA_square (φ : V → W) (s : Bool) (a a' b b' : V) :
    mapA φ (square s a a' b b') = square s (φ a) (φ a') (φ b) (φ b') := by
  cases s <;> simp [square, mapA]

private theorem arcsOf_eq_mapA {U : Type*} [DecidableEq U] (g : U → V) (l : List (U × U)) :
    arcsOf g l = mapA g l.toFinset := by
  ext x
  simp [arcsOf, mapA]

private theorem supp_swap {U : Type*} [DecidableEq U] (l : List (U × U)) :
    supp (l.map Prod.swap).toFinset = supp l.toFinset := by
  ext v
  simp only [supp, Finset.mem_union, Finset.mem_image, List.mem_toFinset, List.mem_map, Prod.exists]
  aesop

private theorem supp_union (A B : Finset (V × V)) : supp (A ∪ B) = supp A ∪ supp B := by
  simp only [supp, Finset.image_union]
  ext v
  simp only [Finset.mem_union]
  tauto

private theorem mem_supp_left {A B : Finset (V × V)} {v : V} (h : v ∈ supp A) : v ∈ supp (A ∪ B) := by
  rw [supp_union]; exact Finset.mem_union_left _ h

private theorem mem_supp_right {A B : Finset (V × V)} {v : V} (h : v ∈ supp B) : v ∈ supp (A ∪ B) := by
  rw [supp_union]; exact Finset.mem_union_right _ h

private theorem not_mem_supp_mapA {φ : V → W} {A : Finset (V × V)} {S : Set V} (hφ : Set.InjOn φ S)
    (hA : ↑(supp A) ⊆ S) {b : V} (hb : b ∈ S) (h : b ∉ supp A) : φ b ∉ supp (mapA φ A) := by
  rw [supp_mapA, Finset.mem_image]
  rintro ⟨v, hv, e⟩
  exact h (hφ (hA hv) hb e ▸ hv)

private theorem mem_supp_pair1 {x y : V} {A : Finset (V × V)} (h : (x, y) ∈ A) : x ∈ supp A :=
  Finset.mem_union_left _ (Finset.mem_image_of_mem Prod.fst h)

private theorem mem_supp_pair2 {x y : V} {A : Finset (V × V)} (h : (x, y) ∈ A) : y ∈ supp A :=
  Finset.mem_union_right _ (Finset.mem_image_of_mem Prod.snd h)

theorem Forces.mem_supp {k : Bool} {A : Finset (V × V)} {x y : V} (h : Forces k A x y) :
    x ∈ supp A ∧ y ∈ supp A := by
  induction h with
  | @alpha x y _ => exact ⟨mem_supp_pair1 (y := y) (by simp), mem_supp_pair2 (x := x) (by simp)⟩
  | @beta x y z _ => exact ⟨mem_supp_pair1 (y := z) (by simp), mem_supp_pair2 (x := z) (by simp)⟩
  | @gamma x y s t _ => exact ⟨mem_supp_pair2 (x := s) (by simp), mem_supp_pair2 (x := s) (by simp)⟩
  | @square s A a a' b b' =>
    cases s
    · exact ⟨mem_supp_right (mem_supp_pair1 (y := a) (by simp [Seven.square])),
        mem_supp_right (mem_supp_pair1 (y := a) (by simp [Seven.square]))⟩
    · exact ⟨mem_supp_right (mem_supp_pair2 (x := a) (by simp [Seven.square])),
        mem_supp_right (mem_supp_pair2 (x := a) (by simp [Seven.square]))⟩
  | @join A x x' y y' =>
    exact ⟨mem_supp_right (mem_supp_pair2 (x := x) (by simp)), mem_supp_right (mem_supp_pair1 (y := x') (by simp))⟩
  | swap _ ih => exact ⟨ih.2, ih.1⟩

theorem Forces.ofInj {φ : V → W} {k : Bool} {A : Finset (V × V)} {x y : V} (h : Forces k A x y)
    (hφ : Set.InjOn φ ↑(supp A)) : Forces k (mapA φ A) (φ x) (φ y) := by
  induction h with
  | @alpha x y h =>
    have e : mapA φ {(x, y)} = {(φ x, φ y)} := by simp [mapA]
    rw [e]
    exact Forces.alpha fun c => h (hφ (mem_supp_pair1 (y := y) (by simp)) (mem_supp_pair2 (x := x) (by simp)) c)
  | @beta x y z h =>
    have e : mapA φ {(x, z), (z, y)} = {(φ x, φ z), (φ z, φ y)} := by simp [mapA]
    rw [e]
    have hs : ∀ v ∈ [x, y, z], v ∈ supp ({(x, z), (z, y)} : Finset (V × V)) := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨mem_supp_pair1 (y := z) (by simp), mem_supp_pair2 (x := z) (by simp), mem_supp_pair2 (x := x) (by simp)⟩
    exact Forces.beta (h.map_on fun a ha b hb c => hφ (hs a ha) (hs b hb) c)
  | @gamma x y s t h =>
    have e : mapA φ {(s, x), (s, y), (x, t), (y, t), (s, t)} =
        {(φ s, φ x), (φ s, φ y), (φ x, φ t), (φ y, φ t), (φ s, φ t)} := by simp [mapA]
    rw [e]
    have hs : ∀ v ∈ [x, y, s, t], v ∈ supp ({(s, x), (s, y), (x, t), (y, t), (s, t)} : Finset (V × V)) := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨mem_supp_pair2 (x := s) (by simp), mem_supp_pair2 (x := s) (by simp),
        mem_supp_pair1 (y := x) (by simp), mem_supp_pair2 (x := s) (by simp)⟩
    exact Forces.gamma (h.map_on fun a ha b hb c => hφ (hs a ha) (hs b hb) c)
  | @square s A a a' b b' h hb hb' hn ih =>
    rw [mapA_union, mapA_square]
    have sub : ↑(supp A) ⊆ (↑(supp (A ∪ Seven.square s a a' b b')) : Set V) := fun v hv => mem_supp_left hv
    have mb := (Forces.square s h hb hb' hn).mem_supp
    exact Forces.square s (ih (hφ.mono sub)) (not_mem_supp_mapA hφ sub mb.1 hb)
      (not_mem_supp_mapA hφ sub mb.2 hb') fun c => hn (hφ mb.1 mb.2 c)
  | @join A x x' y y' h hy hy' hn ih =>
    rw [mapA_union]
    have e : mapA φ {(x, y), (y', x')} = {(φ x, φ y), (φ y', φ x')} := by simp [mapA]
    rw [e]
    have sub : ↑(supp A) ⊆ (↑(supp (A ∪ {(x, y), (y', x')})) : Set V) := fun v hv => mem_supp_left hv
    have mb := (Forces.join h hy hy' hn).mem_supp
    exact Forces.join (ih (hφ.mono sub)) (not_mem_supp_mapA hφ sub mb.1 hy)
      (not_mem_supp_mapA hφ sub mb.2 hy') fun c => hn (hφ mb.1 mb.2 c)
  | swap _ ih => exact Forces.swap (ih hφ)

theorem Obstruction.ofInj {φ : V → W} {A : Finset (V × V)} (h : Obstruction A) (hφ : Set.InjOn φ ↑(supp A)) :
    Obstruction (mapA φ A) := by
  cases h with
  | @chain A B x y h k d =>
    rw [mapA_union]
    have sA : ↑(supp A) ⊆ (↑(supp (A ∪ B)) : Set V) := fun v hv => mem_supp_left hv
    have sB : ↑(supp B) ⊆ (↑(supp (A ∪ B)) : Set V) := fun v hv => mem_supp_right hv
    refine Obstruction.chain (h.ofInj (hφ.mono sA)) (k.ofInj (hφ.mono sB)) ?_
    rw [supp_mapA, supp_mapA, ← Finset.image_inter_of_injOn _ _ (by rw [← Finset.coe_union, ← supp_union]; exact hφ), d]
    simp
  | sporadic l hl g hg =>
    rw [arcsOf_eq_mapA] at hφ ⊢
    have e : mapA φ (mapA g l.toFinset) = mapA (φ ∘ g) l.toFinset := by
      simp [mapA, Finset.image_image, Function.comp_def]
    rw [e, ← arcsOf_eq_mapA]
    refine Obstruction.sporadic l hl _ (hφ.comp hg ?_)
    intro v hv
    rw [supp_mapA]
    exact Finset.mem_coe.2 (Finset.mem_image_of_mem g (Finset.mem_coe.1 hv))
  | sporadicRev l hl g hg =>
    rw [arcsOf_eq_mapA] at hφ ⊢
    have e : mapA φ (mapA g (l.map Prod.swap).toFinset) = mapA (φ ∘ g) (l.map Prod.swap).toFinset := by
      simp [mapA, Finset.image_image, Function.comp_def]
    rw [e, ← arcsOf_eq_mapA]
    refine Obstruction.sporadicRev l hl _ (hφ.comp hg ?_)
    intro v hv
    rw [supp_mapA, supp_swap]
    exact Finset.mem_coe.2 (Finset.mem_image_of_mem g (Finset.mem_coe.1 hv))

end MapA
end Seven
