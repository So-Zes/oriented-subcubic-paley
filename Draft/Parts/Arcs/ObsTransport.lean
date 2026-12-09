module

public import Draft.Parts.Arcs.Transport

@[expose] public section

/-!
# Transport of `Forces` and `Obstruction`

* `Forces.ren`, `Obstruction.ren`: along a renaming that is injective on the support.
* `Forces.rev`, `Obstruction.rev`: reversal of all arcs.
* `Forces.left_mem`, `Forces.right_mem`, `Forces.ne`: the two ends.
-/
namespace Seven

section Obs
variable {V W : Type*} [DecidableEq V] [DecidableEq W] {A B S : Finset (V × V)} {x y : V} {k : Bool}
  {g : V → W}

theorem Forces.ends (h : Forces k A x y) : x ≠ y ∧ x ∈ supp A ∧ y ∈ supp A := by
  induction h with
  | @alpha x y h => exact ⟨h, by simp, by simp⟩
  | @beta x y z h =>
    simp only [List.nodup_cons, List.mem_cons, not_or] at h
    exact ⟨h.1.1, by simp [supp_insert], by simp [supp_insert]⟩
  | @gamma x y s t h =>
    simp only [List.nodup_cons, List.mem_cons, not_or] at h
    exact ⟨h.1.1, by simp [supp_insert], by simp [supp_insert]⟩
  | @square s A a a' b b' h _ _ hn _ =>
    have hsq : ∀ c, c = b ∨ c = b' → c ∈ supp (A ∪ Seven.square s a a' b b') := fun c hc =>
      supp_mono Finset.subset_union_right
        (mem_supp.2 ⟨a, by rcases hc with rfl | rfl <;> cases s <;> simp [Seven.square, Nb]⟩)
    exact ⟨hn, hsq b (Or.inl rfl), hsq b' (Or.inr rfl)⟩
  | @join A x x' y y' h _ _ hn _ =>
    exact ⟨hn, by simp [supp_insert], by simp [supp_insert]⟩
  | @swap k A x y h ih => exact ⟨ih.1.symm, ih.2.2, ih.2.1⟩
theorem Forces.ne (h : Forces k A x y) : x ≠ y := h.ends.1
theorem Forces.left_mem (h : Forces k A x y) : x ∈ supp A := h.ends.2.1
theorem Forces.right_mem (h : Forces k A x y) : y ∈ supp A := h.ends.2.2

@[simp] theorem ren_square (s : Bool) (a a' b b' : V) :
    ren g (square s a a' b b') = square s (g a) (g a') (g b) (g b') := by
  cases s <;> simp [square]

theorem not_mem_supp_ren {u : V} (hg : Set.InjOn g (supp S)) (i : A ⊆ S) (hu : u ∈ supp S) (h : u ∉ supp A) :
    g u ∉ supp (ren g A) := by
  rw [supp_ren]
  intro k
  obtain ⟨w, hw, e⟩ := Finset.mem_image.1 k
  exact h (hg (supp_mono i hw) hu e ▸ hw)

omit [DecidableEq W] in
theorem nodup_map_of_injOn {l : List V} (h : l.Nodup) (hg : Set.InjOn g (supp S)) (hl : ∀ v ∈ l, v ∈ supp S) :
    (l.map g).Nodup :=
  List.Nodup.map_on (fun a ha b hb e => hg (hl a ha) (hl b hb) e) h

theorem Forces.ren (h : Forces k A x y) (hg : Set.InjOn g (supp A)) : Forces k (Seven.ren g A) (g x) (g y) := by
  induction h with
  | @alpha x y h =>
    rw [ren_singleton]
    exact .alpha fun e => h (hg (by simp) (by simp) e)
  | @beta x y z h =>
    rw [ren_insert, ren_singleton]
    exact .beta (by simpa using nodup_map_of_injOn h hg (by simp [supp_insert]))
  | @gamma x y s t h =>
    simp only [ren_insert, ren_singleton]
    exact .gamma (by simpa using nodup_map_of_injOn h hg (by simp [supp_insert]))
  | @square s A a a' b b' h hb hb' hn ih =>
    have i : A ⊆ A ∪ Seven.square s a a' b b' := Finset.subset_union_left
    have mb : ∀ c, c = b ∨ c = b' → c ∈ supp (A ∪ Seven.square s a a' b b') := fun c hc =>
      supp_mono Finset.subset_union_right
        (mem_supp.2 ⟨a, by rcases hc with rfl | rfl <;> cases s <;> simp [Seven.square, Nb]⟩)
    rw [ren_union, ren_square]
    refine .square s (ih (hg.mono (by exact_mod_cast supp_mono i))) (not_mem_supp_ren hg i (mb b (Or.inl rfl)) hb)
      (not_mem_supp_ren hg i (mb b' (Or.inr rfl)) hb') fun e => hn (hg (mb b (Or.inl rfl)) (mb b' (Or.inr rfl)) e)
  | @join A x x' y y' h hy hy' hn ih =>
    have i : A ⊆ A ∪ {(x, y), (y', x')} := Finset.subset_union_left
    have my : y ∈ supp (A ∪ {(x, y), (y', x')}) := by simp [supp_insert]
    have my' : y' ∈ supp (A ∪ {(x, y), (y', x')}) := by simp [supp_insert]
    rw [ren_union, ren_insert, ren_singleton]
    exact .join (ih (hg.mono (by exact_mod_cast supp_mono i))) (not_mem_supp_ren hg i my hy)
      (not_mem_supp_ren hg i my' hy') fun e => hn (hg my my' e)
  | @swap k A x y h ih => exact .swap (ih hg)

theorem Obstruction.ren (h : Obstruction S) (hg : Set.InjOn g (supp S)) : Obstruction (Seven.ren g S) := by
  cases h with
  | @chain A B x y h k d =>
    have iA : supp A ⊆ supp (A ∪ B) := supp_mono Finset.subset_union_left
    have iB : supp B ⊆ supp (A ∪ B) := supp_mono Finset.subset_union_right
    rw [ren_union]
    refine .chain (h.ren (hg.mono (by exact_mod_cast iA))) (k.ren (hg.mono (by exact_mod_cast iB))) ?_
    rw [supp_ren, supp_ren, ← Finset.image_inter_of_injOn, d]
    · simp [Finset.image_insert]
    · refine hg.mono fun v hv => ?_
      simp only [Set.mem_union, Finset.mem_coe] at hv ⊢
      rcases hv with hv | hv
      · exact iA hv
      · exact iB hv
  | sporadic l hl g' hg' =>
    rw [arcsOf_eq_ren, ren_ren, ← arcsOf_eq_ren]
    refine .sporadic l hl _ (hg.comp hg' fun i hi => ?_)
    rw [arcsOf_eq_ren, supp_ren]
    exact Finset.mem_coe.2 (Finset.mem_image_of_mem _ hi)
  | sporadicRev l hl g' hg' =>
    rw [arcsOf_eq_ren, ren_ren, ← arcsOf_eq_ren]
    refine .sporadicRev l hl _ (hg.comp hg' fun i hi => ?_)
    rw [arcsOf_eq_ren, supp_ren]
    refine Finset.mem_coe.2 (Finset.mem_image.2 ⟨i, ?_, rfl⟩)
    have : supp (l.map Prod.swap).toFinset = supp l.toFinset := by
      rw [← supp_rev (A := l.toFinset)]
      congr 1
      ext e
      simp [rev]
    rw [this]; exact hi

theorem Forces.rev (h : Forces k A x y) : Forces k (Seven.rev A) x y := by
  induction h with
  | @alpha x y h => rw [rev_singleton]; exact .swap (.alpha h.symm)
  | @beta x y z h =>
    simp only [rev_insert, rev_singleton]
    rw [Finset.pair_comm]
    refine .swap (.beta ?_)
    simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil,
      not_false_eq_true, List.nodup_nil, and_true] at h ⊢
    exact ⟨⟨fun e => h.1.1 e.symm, h.2⟩, h.1.2⟩
  | @gamma x y s t h =>
    simp only [rev_insert, rev_singleton]
    have e : ({(x, s), (y, s), (t, x), (t, y), (t, s)} : Finset (V × V)) =
        {(t, x), (t, y), (x, s), (y, s), (t, s)} := by
      ext e; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    rw [e]
    refine .gamma ?_
    simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil,
      not_false_eq_true, List.nodup_nil, and_true] at h ⊢
    exact ⟨⟨h.1.1, h.1.2.2, h.1.2.1⟩, ⟨h.2.1.2, h.2.1.1⟩, fun e => h.2.2 e.symm⟩
  | @square s A a a' b b' h hb hb' hn ih =>
    rw [rev_union, rev_square]
    exact .square (!s) ih (by rwa [supp_rev]) (by rwa [supp_rev]) hn
  | @join A x x' y y' h hy hy' hn ih =>
    rw [rev_union, rev_insert, rev_singleton, Finset.pair_comm]
    exact .swap (.join (.swap ih) (by rwa [supp_rev]) (by rwa [supp_rev]) hn.symm)
  | @swap k A x y h ih => exact .swap ih

theorem Obstruction.rev (h : Obstruction S) : Obstruction (Seven.rev S) := by
  cases h with
  | @chain A B x y h k d =>
    rw [rev_union]
    exact .chain h.rev k.rev (by rw [supp_rev, supp_rev, d])
  | sporadic l hl g hg =>
    rw [← rev_eq_ren_swap]
    exact .sporadicRev l hl g hg
  | sporadicRev l hl g hg =>
    rw [rev_eq_ren_swap, rev_rev]
    exact .sporadic l hl g hg

@[simp] theorem obstruction_rev : Obstruction (Seven.rev S) ↔ Obstruction S :=
  ⟨fun h => rev_rev (A := S) ▸ h.rev, Obstruction.rev⟩

end Obs
end Seven
