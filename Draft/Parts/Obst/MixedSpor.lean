module

public import Draft.Parts.Obst.Cls
public import Draft.Parts.Obst.Reduce

@[expose] public section

/-!
# The step with vertices of degree two: the sporadic case

The cubic graph with inequalities B = R ∪ D of a least graph has no nontrivial cut of fewer than three arcs,
so a member of the list in B is a chain without β end spanning B, a necklace, or B itself is a sporadic copy
(`cub_cls`). In the sporadic case, reversing the arc of a pair of D gives a list graph with a map
(`flip_srch`), and this map shows `Mix R D`, a contradiction (`mixMin_not_sporadic`).

`mixedStep_of`: `MixedStep` follows from the two remaining cases `MixedFN` and `MixedNeck`.
-/
namespace Seven.Obst
open Seven

/-- reverse one arc of a list -/
def flipL {k : ℕ} (l : List (Fin k × Fin k)) (a : Fin k × Fin k) : List (Fin k × Fin k) :=
  l.map fun b => if b = a then b.swap else b

theorem flip_noloop : ∀ l ∈ sporadic, ∀ a ∈ l, (∀ e ∈ flipL l a, e.1 ≠ e.2) ∧
    ∀ e ∈ flipL (l.map Prod.swap) a.swap, e.1 ≠ e.2 := by decide +kernel

theorem flip_srch : ∀ l ∈ sporadic, ∀ a ∈ l, srch paleyT (comp (flipL l a)) [] = true ∧
    srch paleyT (comp (flipL (l.map Prod.swap) a.swap)) [] = true := by decide +kernel

theorem flip_maps {l : List (Fin 8 × Fin 8)} (hl : l ∈ sporadic) {a : Fin 8 × Fin 8} (ha : a ∈ l) :
    LMaps (flipL l a) ∧ LMaps (flipL (l.map Prod.swap) a.swap) :=
  ⟨(lmaps_iff_srch _ (flip_noloop l hl a ha).1).2 (flip_srch l hl a ha).1,
    (lmaps_iff_srch _ (flip_noloop l hl a ha).2).2 (flip_srch l hl a ha).2⟩

theorem paley_ne {a b : Fin 7} (h : paley a b) : a ≠ b := by
  rintro rfl; revert h; revert a; unfold paley; decide

theorem mem_flipL {k : ℕ} {l : List (Fin k × Fin k)} {a b : Fin k × Fin k} (hb : b ∈ l) :
    (b ≠ a → b ∈ flipL l a) ∧ (b = a → b.swap ∈ flipL l a) := by
  refine ⟨fun n => List.mem_map.2 ⟨b, hb, ite_eq_right n⟩, fun e => List.mem_map.2 ⟨b, hb, ite_eq_left e⟩⟩

/-- a map of the list with one arc of D reversed gives `Mix R D` -/
theorem mix_of_flip {R D : Finset (ℕ × ℕ)} (disj : Disjoint R D) {L : List (Fin 8 × Fin 8)} {g : Fin 8 → ℕ}
    (hg : Set.InjOn g ↑(supp L.toFinset)) (hB : R ∪ D = arcsOf g L) {a : Fin 8 × Fin 8} (ha : a ∈ L)
    (hD : (g a.1, g a.2) ∈ D) (hm : LMaps (flipL L a)) : Mix R D := by
  classical
  obtain ⟨h, hh⟩ := hm
  let f : ℕ → Fin 7 := fun v => h (Function.invFunOn g (supp L.toFinset : Set (Fin 8)) v)
  have cg : ∀ b ∈ supp L.toFinset, f (g b) = h b := fun b hb => by
    show h _ = _
    rw [hg.leftInvOn_invFunOn hb]
  have key : ∀ e ∈ R ∪ D, ∃ b ∈ L, e = (g b.1, g b.2) := by
    intro e he
    rw [hB] at he
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 he)
    exact ⟨b, hb, rfl⟩
  have val : ∀ b ∈ L, f (g b.1) = h b.1 ∧ f (g b.2) = h b.2 := fun b hb =>
    ⟨cg _ (fst_mem_supp (List.mem_toFinset.2 hb)), cg _ (snd_mem_supp (List.mem_toFinset.2 hb))⟩
  refine ⟨f, fun r hr => ?_, fun d hd => ?_⟩
  · obtain ⟨b, hb, rfl⟩ := key r (Finset.mem_union_left _ hr)
    by_cases e : b = a
    · subst e
      exact absurd hD (Finset.disjoint_left.1 disj hr)
    · show paley (f (g b.1)) (f (g b.2))
      rw [(val b hb).1, (val b hb).2]
      exact hh b ((mem_flipL hb).1 e)
  · obtain ⟨b, hb, rfl⟩ := key d (Finset.mem_union_right _ hd)
    rw [(val b hb).1, (val b hb).2]
    by_cases e : b = a
    · exact (paley_ne (hh _ ((mem_flipL hb).2 e))).symm
    · exact paley_ne (hh b ((mem_flipL hb).1 e))

theorem mixMin_not_sporadic {R D : Finset (ℕ × ℕ)} (M : MixMin R D) (hD : D.Nonempty)
    (h : ∃ l ∈ sporadic, ∃ g : Fin 8 → ℕ, Set.InjOn g ↑(supp l.toFinset) ∧
      (R ∪ D = arcsOf g l ∨ R ∪ D = arcsOf g (l.map Prod.swap))) : False := by
  obtain ⟨d, hd⟩ := hD
  obtain ⟨l, hl, g, hg, hB | hB⟩ := h
  · have m : d ∈ arcsOf g l := hB ▸ Finset.mem_union_right _ hd
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 m)
    exact M.nomix (mix_of_flip M.disj hg hB hb hd (flip_maps hl hb).1)
  · have m : d ∈ arcsOf g (l.map Prod.swap) := hB ▸ Finset.mem_union_right _ hd
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 m)
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hb
    have hg' : Set.InjOn g ↑(supp (l.map Prod.swap).toFinset) := by rwa [supp_toFinset_swap']
    exact M.nomix (mix_of_flip M.disj hg' hB hb hd (flip_maps hl hc).2)

theorem MixMin.cub {R D : Finset (ℕ × ℕ)} (M : MixMin R D) : Cub (R ∪ D) := ⟨M.ori, M.cubic, M.three⟩

/-- the remaining case of a chain without β end spanning the cubic graph with inequalities -/
def MixedFN : Prop := ∀ A : Finset (ℕ × ℕ), Least A → (twos A).Nonempty →
  ∀ (P Q : Finset (ℕ × ℕ)) (x y : ℕ), FN false P x y → FN true Q x y → supp P ∩ supp Q = {x, y} →
    del A (twos A) ∪ pairs A = P ∪ Q → False

/-- the remaining case of a necklace -/
def MixedNeck : Prop := ∀ A : Finset (ℕ × ℕ), Least A → (twos A).Nonempty →
  Necklace (del A (twos A) ∪ pairs A) → False

theorem mixedStep_of (h1 : MixedFN) (h2 : MixedNeck) : MixedStep := by
  intro A L hz S hS oS
  have M := L.mixMin
  rcases cub_cls M.cub hS oS with ⟨P, Q, x, y, hP, hQ, d, e⟩ | hn | hs
  · exact h1 A L hz P Q x y hP hQ d e
  · exact h2 A L hz hn
  · have hD : (pairs A).Nonempty := by
      obtain ⟨z, hz'⟩ := hz
      exact ⟨_, Finset.mem_image_of_mem _ hz'⟩
    exact mixMin_not_sporadic M hD hs

end Seven.Obst
