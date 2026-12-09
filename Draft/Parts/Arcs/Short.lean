module

public import Draft.Parts.Arcs.Transport

@[expose] public section

/-!
# Short cycles

* `HasShort A`: A has a cycle of length three or four (the negation of `Girth5`).
* `Robust A`: A has a short cycle, also after the deletion of any one arc.
* `Three A v`: v has three different neighbours.
* Boolean checks `shortB`, `robustB`, `threeB` for explicit lists, with soundness, and transport along renamings.
-/
namespace Seven

section Short
variable {V W : Type*} [DecidableEq V] [DecidableEq W] {A B S : Finset (V × V)} {g : V → W} {v : V}

/-- a cycle of length three or four -/
def HasShort (A : Finset (V × V)) : Prop :=
  (∃ a b c, Nb A a b ∧ Nb A b c ∧ Nb A c a) ∨
    ∃ a b c d, a ≠ c ∧ b ≠ d ∧ Nb A a b ∧ Nb A b c ∧ Nb A c d ∧ Nb A d a

/-- a short cycle, also after the deletion of any one arc -/
def Robust (A : Finset (V × V)) : Prop := HasShort A ∧ ∀ e ∈ A, HasShort (A.erase e)

/-- three different neighbours -/
def Three (A : Finset (V × V)) (v : V) : Prop :=
  ∃ p q r, p ≠ q ∧ p ≠ r ∧ q ≠ r ∧ Nb A v p ∧ Nb A v q ∧ Nb A v r

omit [DecidableEq V] in
theorem HasShort.mono (s : A ⊆ B) (h : HasShort A) : HasShort B := by
  rcases h with ⟨a, b, c, h, k, l⟩ | ⟨a, b, c, d, p, q, h, k, l, m⟩
  · exact Or.inl ⟨a, b, c, h.mono s, k.mono s, l.mono s⟩
  · exact Or.inr ⟨a, b, c, d, p, q, h.mono s, k.mono s, l.mono s, m.mono s⟩

omit [DecidableEq V] in
theorem Girth5.not_short (g : Girth5 A) : ¬ HasShort A := by
  rintro (⟨a, b, c, h, k, l⟩ | ⟨a, b, c, d, p, q, h, k, l, m⟩)
  · exact g.three a b c h k l.symm
  · exact g.four a b c d p q h k l m

theorem HasShort.ren (h : HasShort A) (hg : Set.InjOn g (supp A)) : HasShort (Seven.ren g A) := by
  rcases h with ⟨a, b, c, h, k, l⟩ | ⟨a, b, c, d, p, q, h, k, l, m⟩
  · exact Or.inl ⟨g a, g b, g c, h.ren, k.ren, l.ren⟩
  · refine Or.inr ⟨g a, g b, g c, g d, fun e => p (hg h.left_mem k.right_mem e),
      fun e => q (hg h.right_mem l.right_mem e), h.ren, k.ren, l.ren, m.ren⟩

omit [DecidableEq V] in
theorem Three.mono (s : A ⊆ B) (h : Three A v) : Three B v := by
  obtain ⟨p, q, r, a, b, c, x, y, z⟩ := h
  exact ⟨p, q, r, a, b, c, x.mono s, y.mono s, z.mono s⟩
theorem Three.ren (h : Three A v) (hg : Set.InjOn g (supp A)) : Three (Seven.ren g A) (g v) := by
  obtain ⟨p, q, r, a, b, c, x, y, z⟩ := h
  exact ⟨g p, g q, g r, fun e => a (hg x.right_mem y.right_mem e), fun e => b (hg x.right_mem z.right_mem e),
    fun e => c (hg y.right_mem z.right_mem e), x.ren, y.ren, z.ren⟩

theorem Robust.short (h : Robust A) : HasShort A := h.1
theorem Robust.mono (s : A ⊆ B) (h : Robust A) : Robust B := by
  refine ⟨h.1.mono s, fun e _ => ?_⟩
  by_cases k : e ∈ A
  · exact (h.2 e k).mono (Finset.erase_subset_erase e s)
  · exact h.1.mono fun x hx => Finset.mem_erase.2 ⟨fun r => k (r ▸ hx), s hx⟩
theorem Robust.erase_self (h : Robust A) (e : V × V) : HasShort (A.erase e) := by
  by_cases k : e ∈ A
  · exact h.2 e k
  · rw [Finset.erase_eq_of_notMem k]; exact h.1
/-- after the deletion of any arc a short cycle remains -/
theorem Robust.erase (h : Robust A) (s : A ⊆ S) (e : V × V) : HasShort (S.erase e) :=
  (h.erase_self e).mono (Finset.erase_subset_erase e s)
/-- two robust parts without common arc: a short cycle remains after the deletion of two arcs -/
theorem Robust.erase₂ (h₁ : Robust A) (h₂ : Robust B) (d : Disjoint A B) (s₁ : A ⊆ S) (s₂ : B ⊆ S)
    (e f : V × V) : HasShort ((S.erase e).erase f) := by
  by_cases k : f ∈ A
  · have k' : f ∉ B := Finset.disjoint_left.1 d k
    exact (h₂.erase_self e).mono fun x hx =>
      Finset.mem_erase.2 ⟨fun r => k' (r ▸ Finset.mem_of_mem_erase hx), Finset.erase_subset_erase e s₂ hx⟩
  · exact (h₁.erase_self e).mono fun x hx =>
      Finset.mem_erase.2 ⟨fun r => k (r ▸ Finset.mem_of_mem_erase hx), Finset.erase_subset_erase e s₁ hx⟩

theorem Robust.ren (h : Robust A) (hg : Set.InjOn g (supp A)) : Robust (Seven.ren g A) := by
  refine ⟨h.1.ren hg, fun e' he' => ?_⟩
  obtain ⟨e, he, rfl⟩ := mem_ren.1 he'
  have sub : supp (A.erase e) ⊆ supp A := supp_mono (Finset.erase_subset e A)
  refine ((h.2 e he).ren (hg.mono (by exact_mod_cast sub))).mono fun x hx => ?_
  obtain ⟨a, ha, rfl⟩ := mem_ren.1 hx
  obtain ⟨ne, ha⟩ := Finset.mem_erase.1 ha
  exact Finset.mem_erase.2 ⟨fun r => ne (injOn_arcs hg ha he r), map_mem_ren ha⟩

/-! ### Boolean checks for explicit lists -/

/-- adjacency in a list of arcs -/
def nbB (l : List (V × V)) (a b : V) : Bool := l.any fun e => (e.1 == a && e.2 == b) || (e.1 == b && e.2 == a)
/-- arcs in both directions -/
def dartsL (l : List (V × V)) : List (V × V) := l ++ l.map Prod.swap
/-- a triangle or a 4-cycle -/
def shortB (l : List (V × V)) : Bool :=
  (dartsL l).any fun d => (dartsL l).any fun d' => d.2 == d'.1 && (nbB l d'.2 d.1 ||
    (!(d.1 == d'.2) && (dartsL l).any fun d'' => d'.2 == d''.1 && !(d.2 == d''.2) && nbB l d''.2 d.1))
/-- a short cycle after the deletion of any arc -/
def robustB (l : List (V × V)) : Bool := shortB l && l.all fun e => shortB (l.filter fun e' => !(e' == e))
/-- the neighbours in a list -/
def nbsL (l : List (V × V)) (v : V) : List V := (dartsL l).filterMap fun d => if d.1 == v then some d.2 else none
/-- every vertex has three different neighbours -/
def threeB (l : List (V × V)) : Bool := (dartsL l).all fun d => decide (3 ≤ (nbsL l d.1).dedup.length)

variable {l : List (V × V)} {a b : V}

theorem nb_of_nbB (h : nbB l a b = true) : Nb l.toFinset a b := by
  simp only [nbB, List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨p, q⟩, he, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := h
  · subst h1 h2; exact Or.inl (List.mem_toFinset.2 he)
  · subst h1 h2; exact Or.inr (List.mem_toFinset.2 he)
theorem nb_of_dart {d : V × V} (h : d ∈ dartsL l) : Nb l.toFinset d.1 d.2 := by
  rcases List.mem_append.1 h with h | h
  · exact Or.inl (List.mem_toFinset.2 h)
  · obtain ⟨e, he, rfl⟩ := List.mem_map.1 h
    exact Or.inr (List.mem_toFinset.2 he)

theorem short_of_shortB (h : shortB l = true) : HasShort l.toFinset := by
  simp only [shortB, List.any_eq_true, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true',
    beq_eq_false_iff_ne] at h
  obtain ⟨⟨a, b⟩, hd, ⟨b', c⟩, hd', e, h⟩ := h
  dsimp only at e h
  subst e
  rcases h with h | ⟨ne, ⟨c', d⟩, hd'', ⟨e', ne'⟩, h⟩
  · exact Or.inl ⟨a, b, c, nb_of_dart hd, nb_of_dart hd', nb_of_nbB h⟩
  · dsimp only at e' ne' h ne
    subst e'
    exact Or.inr ⟨a, b, c, d, ne, ne', nb_of_dart hd, nb_of_dart hd', nb_of_dart hd'', nb_of_nbB h⟩

theorem robust_of_robustB (h : robustB l = true) : Robust l.toFinset := by
  simp only [robustB, Bool.and_eq_true, List.all_eq_true] at h
  refine ⟨short_of_shortB h.1, fun e he => ?_⟩
  have := short_of_shortB (h.2 e (List.mem_toFinset.1 he))
  have eq : (l.filter fun e' => !(e' == e)).toFinset = l.toFinset.erase e := by
    ext x; simp [and_comm]
  rwa [eq] at this

theorem three_of_threeB (h : threeB l = true) (hv : v ∈ supp l.toFinset) : Three l.toFinset v := by
  obtain ⟨w, hw⟩ := mem_supp.1 hv
  have hd : (v, w) ∈ dartsL l := by
    rcases hw with hw | hw
    · exact List.mem_append_left _ (List.mem_toFinset.1 hw)
    · exact List.mem_append_right _ (List.mem_map.2 ⟨_, List.mem_toFinset.1 hw, rfl⟩)
  simp only [threeB, List.all_eq_true, decide_eq_true_eq] at h
  have h3 := h _ hd
  have nd := List.nodup_dedup (nbsL l v)
  have mem : ∀ x ∈ (nbsL l v).dedup, Nb l.toFinset v x := fun x hx => by
    rw [List.mem_dedup, nbsL, List.mem_filterMap] at hx
    obtain ⟨d, hd, k⟩ := hx
    by_cases e : d.1 = v
    · simp only [e, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at k
      have := nb_of_dart hd
      rwa [e, k] at this
    · simp [e] at k
  match hl : (nbsL l v).dedup, h3, nd with
  | p :: q :: r :: _, _, nd =>
    simp only [List.nodup_cons, List.mem_cons, not_or] at nd
    refine ⟨p, q, r, nd.1.1, nd.1.2.1, nd.2.1.1, mem p ?_, mem q ?_, mem r ?_⟩ <;> rw [hl] <;> simp

end Short
end Seven
