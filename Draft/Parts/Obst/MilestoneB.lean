module

public import Draft.Parts.Obst.Main

@[expose] public section

/-!
# Milestone B from the main theorem

* `forces_bad`: a chain with equal labels contains a triangle or a K2,3; a chain with different labels contains
  one, or is an arc or a path of length two between its ends.
* `obs_bad`: a member of the list contains a triangle or a K2,3, or is a copy of the cube list or of its reversal.
* `copy_labelling`: a connected relation of maximum valency three that contains a copy of a cubic list on eight
  vertices is that copy; a map of the list to `second` gives a labelling.
* `milestoneB_of`: the main theorem implies Milestone B.
-/
namespace Seven.Obst
open Seven

section
variable {V : Type*} [DecidableEq V]

def HasTri (A : Finset (V × V)) : Prop := ∃ a b c, Nb A a b ∧ Nb A b c ∧ Nb A a c
def HasK (A : Finset (V × V)) : Prop := ∃ x y a b c, x ≠ y ∧ [a, b, c].Nodup ∧
  Nb A x a ∧ Nb A x b ∧ Nb A x c ∧ Nb A y a ∧ Nb A y b ∧ Nb A y c
def Bad (A : Finset (V × V)) : Prop := HasTri A ∨ HasK A

omit [DecidableEq V] in
theorem nb_mono {A B : Finset (V × V)} (h : A ⊆ B) {u v : V} (n : Nb A u v) : Nb B u v :=
  n.imp (fun k => h k) (fun k => h k)

omit [DecidableEq V] in
theorem Bad.mono {A B : Finset (V × V)} (h : A ⊆ B) : Bad A → Bad B := by
  rintro (⟨a, b, c, h1, h2, h3⟩ | ⟨x, y, a, b, c, n, d, h1, h2, h3, h4, h5, h6⟩)
  · exact Or.inl ⟨a, b, c, nb_mono h h1, nb_mono h h2, nb_mono h h3⟩
  · exact Or.inr ⟨x, y, a, b, c, n, d, nb_mono h h1, nb_mono h h2, nb_mono h h3, nb_mono h h4,
      nb_mono h h5, nb_mono h h6⟩

theorem nb_square (s : Bool) {a a' b b' u v : V} (hu : u = a ∨ u = a') (hv : v = b ∨ v = b') :
    Nb (square s a a' b b') u v := by
  cases s <;> rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> simp [square, Nb]

theorem forces_bad {k : Bool} {A : Finset (V × V)} {x y : V} (h : Forces k A x y) :
    Bad A ∨ (k = false ∧ x ≠ y ∧ (Nb A x y ∨ ∃ z, z ≠ x ∧ z ≠ y ∧ Nb A x z ∧ Nb A z y)) := by
  induction h with
  | alpha h => exact Or.inr ⟨rfl, h, Or.inl (Or.inl (by simp))⟩
  | @beta x y z h =>
    have h1 : x ≠ y := by rintro rfl; simp at h
    have h2 : z ≠ x := by rintro rfl; simp at h
    have h3 : z ≠ y := by rintro rfl; simp at h
    exact Or.inr ⟨rfl, h1, Or.inr ⟨z, h2, h3, Or.inl (by simp), Or.inl (by simp)⟩⟩
  | @gamma x y s t _ => exact Or.inl (Or.inl ⟨s, x, t, Or.inl (by simp), Or.inl (by simp), Or.inl (by simp)⟩)
  | @square s C a a' b b' _ hb hb' hn ih =>
    left
    have ab : ∀ u v, (u = a ∨ u = a') → (v = b ∨ v = b') → Nb (C ∪ square s a a' b b') u v :=
      fun u v hu hv => nb_mono Finset.subset_union_right (nb_square s hu hv)
    rcases ih with bad | ⟨-, ne, n | ⟨z, za, za', n1, n2⟩⟩
    · exact bad.mono Finset.subset_union_left
    · exact Or.inl ⟨a, b, a', ab a b (Or.inl rfl) (Or.inl rfl), (ab a' b (Or.inr rfl) (Or.inl rfl)).symm,
        nb_mono Finset.subset_union_left n⟩
    · have zs : z ∈ supp C := mem_supp.2 ⟨a, n1.symm⟩
      have zb : z ≠ b := fun e => hb (e ▸ zs)
      have zb' : z ≠ b' := fun e => hb' (e ▸ zs)
      refine Or.inr ⟨a, a', b, b', z, ne, by simp [hn, zb.symm, zb'.symm], ab a b (Or.inl rfl) (Or.inl rfl),
        ab a b' (Or.inl rfl) (Or.inr rfl), nb_mono Finset.subset_union_left n1,
        ab a' b (Or.inr rfl) (Or.inl rfl), ab a' b' (Or.inr rfl) (Or.inr rfl),
        nb_mono Finset.subset_union_left n2.symm⟩
  | join _ _ _ _ ih =>
    left
    rcases ih with bad | ⟨h, -⟩
    · exact bad.mono Finset.subset_union_left
    · exact absurd h (by decide)
  | swap _ ih =>
    rcases ih with bad | ⟨k, ne, n | ⟨z, zx, zy, n1, n2⟩⟩
    · exact Or.inl bad
    · exact Or.inr ⟨k, ne.symm, Or.inl n.symm⟩
    · exact Or.inr ⟨k, ne.symm, Or.inr ⟨z, zy, zx, n2.symm, n1.symm⟩⟩

theorem nb_arcsOf {k : ℕ} (g : Fin k → V) {l : List (Fin k × Fin k)} {a b : Fin k}
    (h : (a, b) ∈ l ∨ (b, a) ∈ l) : Nb (arcsOf g l) (g a) (g b) :=
  h.imp (fun h => List.mem_toFinset.2 (List.mem_map.2 ⟨_, h, rfl⟩))
    (fun h => List.mem_toFinset.2 (List.mem_map.2 ⟨_, h, rfl⟩))

/-- the cube list -/
def cubeL : List (Fin 8 × Fin 8) :=
  [(1,0),(0,2),(0,4),(1,3),(5,1),(2,3),(6,2),(7,3),(4,5),(6,4),(7,5),(7,6)]

theorem obs_bad {S : Finset (V × V)} (h : Obstruction S) :
    Bad S ∨ ∃ g : Fin 8 → V, Set.InjOn g ↑(supp cubeL.toFinset) ∧
      (S = arcsOf g cubeL ∨ S = arcsOf g (cubeL.map Prod.swap)) := by
  cases h with
  | chain _ hB _ =>
    left
    rcases forces_bad hB with bad | ⟨h, -⟩
    · exact bad.mono Finset.subset_union_right
    · exact absurd h (by decide)
  | sporadic l hl g hg =>
    simp only [sporadic, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl | rfl
    · exact Or.inl (Or.inl ⟨g 0, g 1, g 2, nb_arcsOf g (by decide), nb_arcsOf g (by decide),
        nb_arcsOf g (by decide)⟩)
    · exact Or.inl (Or.inl ⟨g 0, g 1, g 2, nb_arcsOf g (by decide), nb_arcsOf g (by decide),
        nb_arcsOf g (by decide)⟩)
    · exact Or.inl (Or.inl ⟨g 0, g 1, g 2, nb_arcsOf g (by decide), nb_arcsOf g (by decide),
        nb_arcsOf g (by decide)⟩)
    · exact Or.inr ⟨g, hg, Or.inl rfl⟩
  | sporadicRev l hl g hg =>
    simp only [sporadic, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl | rfl
    · exact Or.inl (Or.inl ⟨g 0, g 1, g 2, nb_arcsOf g (by decide), nb_arcsOf g (by decide),
        nb_arcsOf g (by decide)⟩)
    · exact Or.inl (Or.inl ⟨g 0, g 1, g 2, nb_arcsOf g (by decide), nb_arcsOf g (by decide),
        nb_arcsOf g (by decide)⟩)
    · exact Or.inl (Or.inl ⟨g 0, g 1, g 2, nb_arcsOf g (by decide), nb_arcsOf g (by decide),
        nb_arcsOf g (by decide)⟩)
    · exact Or.inr ⟨g, hg, Or.inr rfl⟩
end

theorem deg_cubeL : ∀ a, deg cubeL.toFinset a = 3 := by decide +kernel
theorem deg_cubeL' : ∀ a, deg (cubeL.map Prod.swap).toFinset a = 3 := by decide +kernel

/-- maps of the cube list and of its reversal to `second` -/
theorem second_cubeL : ∀ e ∈ cubeL.toFinset, second (![0, 4, 1, 2, 3, 1, 0, 6] e.1) (![0, 4, 1, 2, 3, 1, 0, 6] e.2) := by
  unfold second; decide +kernel
theorem second_cubeL' : ∀ e ∈ (cubeL.map Prod.swap).toFinset,
    second (![0, 1, 2, 3, 2, 4, 5, 6] e.1) (![0, 1, 2, 3, 2, 4, 5, 6] e.2) := by
  unfold second; decide +kernel

theorem copy_labelling {n : ℕ} {D : Fin n → Fin n → Prop} (asym : IsAsymmetric D)
    (hcut : ∀ X : Finset (Fin n), X ⊂ Finset.univ → X.Nonempty → (cut (arcsRel D) X).Nonempty)
    (val : ∀ v, valency D v ≤ 3) {L : Finset (Fin 8 × Fin 8)}
    (hdeg : ∀ a ∈ supp L, deg L a = 3) {a0 : Fin 8} (ha0 : a0 ∈ supp L) (h0 : Fin 8 → Fin 7)
    (hsec : ∀ e ∈ L, second (h0 e.1) (h0 e.2))
    {g : Fin 8 → Fin n} (ij : Set.InjOn g (supp L : Set (Fin 8))) (sub : ren g L ⊆ arcsRel D) :
    ∃ c : Fin n → Fin 7, IsDirectedLabelling D c := by
  classical
  have dS : ∀ a ∈ supp L, deg (ren g L) (g a) = 3 := fun a ha => by rw [deg_ren ij ha, hdeg a ha]
  have full : ∀ e ∈ arcsRel D, e ∉ ren g L → ∀ w, (e.1 = w ∨ e.2 = w) → w ∈ supp (ren g L) → False := by
    intro e he hS w hw ws
    rw [supp_ren] at ws
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 ws
    obtain ⟨x, y⟩ := e
    have d1 := deg_mono (Finset.insert_subset he sub) (g a)
    rw [deg_insert hS, dS a ha, deg_arcsRel asym] at d1
    have d2 := val (g a)
    simp only at hw
    rcases hw with rfl | rfl
    · rw [ite_eq_left rfl] at d1; omega
    · rw [ite_eq_left rfl] at d1; omega
  have univ : ∀ v : Fin n, v ∈ supp (ren g L) := by
    by_contra hv
    push Not at hv
    obtain ⟨v, hv⟩ := hv
    have ss : supp (ren g L) ⊂ Finset.univ :=
      Finset.ssubset_iff_subset_ne.2 ⟨Finset.subset_univ _, fun e => hv (by rw [e]; exact Finset.mem_univ v)⟩
    have ne : (supp (ren g L)).Nonempty :=
      ⟨g a0, by rw [supp_ren]; exact Finset.mem_image_of_mem _ ha0⟩
    obtain ⟨e, he⟩ := hcut _ ss ne
    obtain ⟨eA, ec⟩ := mem_cut.1 he
    have eS : e ∉ ren g L := fun m => ec ⟨fun _ => snd_mem_supp m, fun _ => fst_mem_supp m⟩
    by_cases h1 : e.1 ∈ supp (ren g L)
    · exact full e eA eS _ (Or.inl rfl) h1
    · have h2 : e.2 ∈ supp (ren g L) := by by_contra h2; exact ec ⟨fun k => absurd k h1, fun k => absurd k h2⟩
      exact full e eA eS _ (Or.inr rfl) h2
  have all : ∀ u v, D u v → (u, v) ∈ ren g L := by
    intro u v huv
    by_contra hS
    exact full (u, v) (mem_arcsRel'.2 huv) hS u (Or.inl rfl) (univ u)
  let c : Fin n → Fin 7 := fun v => h0 (Function.invFunOn g (supp L : Set (Fin 8)) v)
  have cg : ∀ a ∈ supp L, c (g a) = h0 a := fun a ha => by
    show h0 _ = _
    rw [ij.leftInvOn_invFunOn ha]
  refine ⟨c, directed_of_tournament D second second_tournament c fun u v huv => ?_⟩
  obtain ⟨⟨a, b⟩, hab, e⟩ := mem_ren.1 (all u v huv)
  simp only [Prod.mk.injEq] at e
  rw [← e.1, ← e.2, cg _ (fst_mem_supp hab), cg _ (snd_mem_supp hab)]
  exact hsec _ hab

theorem milestoneB_of (main : Stmt.MainTheorem) : Stmt.MilestoneB := by
  intro n D asym conn val tri k23
  by_cases hm : ∃ f : Fin n → Fin 7, ∀ u v, D u v → paley (f u) (f v)
  · obtain ⟨f, hf⟩ := hm
    exact ⟨f, directed_of_tournament D paley paley_extension.1 f hf⟩
  · obtain ⟨S, oS, hS⟩ := not_not.1 (mt (main D asym val).2 hm)
    have sub : S ⊆ arcsRel D := fun e he => mem_arcsRel.2 (hS e he)
    rcases obs_bad oS with bad | ⟨g, hg, e⟩
    · exfalso
      rcases bad.mono sub with ⟨a, b, c, h1, h2, h3⟩ | ⟨x, y, a, b, c, xy, d, h1, h2, h3, h4, h5, h6⟩
      · exact no_triangle_arcsRel asym tri a b c h1 h2 h3
      · exact no_k23_arcsRel asym k23 x y a b c xy d h1 h2 h3 h4 h5 h6
    · have hs : ∀ a, a ∈ supp cubeL.toFinset := fun a => deg_pos.1 (by rw [deg_cubeL]; norm_num)
      have inj : Function.Injective g := fun a b k => hg (hs a) (hs b) k
      have hcut := cut_nonempty_of_connected conn
      rcases e with rfl | rfl
      · rw [arcsOf_eq_ren] at sub
        exact copy_labelling asym hcut val (fun a _ => deg_cubeL a) (hs 0) _ second_cubeL
          (fun a _ b _ k => inj k) sub
      · rw [arcsOf_eq_ren] at sub
        exact copy_labelling asym hcut val (fun a _ => deg_cubeL' a)
          (deg_pos.1 (by rw [deg_cubeL' 0]; norm_num)) _ second_cubeL' (fun a _ b _ k => inj k) sub

end Seven.Obst
