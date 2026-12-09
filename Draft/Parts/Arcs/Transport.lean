module

public import Draft.Parts.Arcs.Patch

@[expose] public section

/-!
# Renaming and reversal

* `ren g A`: the arcs renamed by g.  If g is injective on the support, all notions are transported.
* `rev A`: all arcs reversed.  `Maps (rev A) ↔ Maps A` through x ↦ −x.
-/
namespace Seven

section Ren
variable {V W : Type*} [DecidableEq V] [DecidableEq W] {A B : Finset (V × V)} {X : Finset V} {g : V → W}
  {u v x y : V}

/-- rename the vertices -/
def ren (g : V → W) (A : Finset (V × V)) : Finset (W × W) := A.image fun e => (g e.1, g e.2)

omit [DecidableEq V] in
theorem mem_ren {e : W × W} : e ∈ ren g A ↔ ∃ a ∈ A, (g a.1, g a.2) = e := Finset.mem_image
omit [DecidableEq V] in
theorem map_mem_ren (h : (u, v) ∈ A) : (g u, g v) ∈ ren g A := Finset.mem_image_of_mem _ h
omit [DecidableEq V] in
theorem ren_mono (h : A ⊆ B) : ren g A ⊆ ren g B := Finset.image_subset_image h
@[simp] theorem ren_union : ren g (A ∪ B) = ren g A ∪ ren g B := Finset.image_union _ _
omit [DecidableEq V] in
@[simp] theorem ren_empty : ren g (∅ : Finset (V × V)) = ∅ := rfl
omit [DecidableEq V] in
@[simp] theorem ren_singleton : ren g {(x, y)} = {(g x, g y)} := by simp [ren]
@[simp] theorem ren_insert : ren g (insert (x, y) A) = insert (g x, g y) (ren g A) := by simp [ren]
omit [DecidableEq V] in
theorem ren_ren {Z : Type*} [DecidableEq Z] (h : W → Z) : ren h (ren g A) = ren (h ∘ g) A := by
  simp [ren, Finset.image_image, Function.comp_def]
theorem ren_id : ren id A = A := by simp [ren]
theorem arcsOf_eq_ren {k : ℕ} (g : Fin k → V) (l : List (Fin k × Fin k)) : arcsOf g l = ren g l.toFinset := by
  ext e; simp [arcsOf, ren]

omit [DecidableEq V] in
theorem nb_ren {a b : W} : Nb (ren g A) a b ↔ ∃ u v, Nb A u v ∧ g u = a ∧ g v = b := by
  simp only [Nb, mem_ren, Prod.exists, Prod.mk.injEq]
  constructor
  · rintro (⟨u, v, h, rfl, rfl⟩ | ⟨u, v, h, rfl, rfl⟩)
    · exact ⟨u, v, Or.inl h, rfl, rfl⟩
    · exact ⟨v, u, Or.inr h, rfl, rfl⟩
  · rintro ⟨u, v, h | h, rfl, rfl⟩
    · exact Or.inl ⟨u, v, h, rfl, rfl⟩
    · exact Or.inr ⟨v, u, h, rfl, rfl⟩
omit [DecidableEq V] in
theorem Nb.ren (h : Nb A u v) : Nb (ren g A) (g u) (g v) := nb_ren.2 ⟨u, v, h, rfl, rfl⟩

@[simp] theorem supp_ren : supp (ren g A) = (supp A).image g := by
  ext a
  simp only [mem_supp, nb_ren, Finset.mem_image]
  constructor
  · rintro ⟨b, u, v, h, rfl, rfl⟩; exact ⟨u, ⟨v, h⟩, rfl⟩
  · rintro ⟨u, ⟨v, h⟩, rfl⟩
    exact ⟨g v, u, v, h, rfl, rfl⟩

omit [DecidableEq W] in
/-- the arcs are not identified if g is injective on the support -/
theorem injOn_arcs (hg : Set.InjOn g (supp A)) : Set.InjOn (fun e : V × V => (g e.1, g e.2)) A := by
  rintro ⟨a, b⟩ h ⟨c, d⟩ k e
  simp only [Prod.mk.injEq] at e ⊢
  exact ⟨hg (left_mem_supp h) (left_mem_supp k) e.1, hg (right_mem_supp h) (right_mem_supp k) e.2⟩
theorem card_ren (hg : Set.InjOn g (supp A)) : (ren g A).card = A.card :=
  Finset.card_image_of_injOn (injOn_arcs hg)
theorem card_ren_sub (hg : Set.InjOn g (supp A)) (h : B ⊆ A) : (ren g B).card = B.card :=
  card_ren (hg.mono (by exact_mod_cast supp_mono h))
theorem card_supp_ren (hg : Set.InjOn g (supp A)) : (supp (ren g A)).card = (supp A).card := by
  rw [supp_ren, Finset.card_image_of_injOn hg]

theorem mem_ren_iff (hg : Set.InjOn g (supp A)) (hu : u ∈ supp A) (hv : v ∈ supp A) :
    (g u, g v) ∈ ren g A ↔ (u, v) ∈ A := by
  refine ⟨fun h => ?_, map_mem_ren⟩
  obtain ⟨⟨a, b⟩, h, e⟩ := mem_ren.1 h
  simp only [Prod.mk.injEq] at e
  rwa [← hg (left_mem_supp h) hu e.1, ← hg (right_mem_supp h) hv e.2]
theorem nb_ren_iff (hg : Set.InjOn g (supp A)) (hu : u ∈ supp A) (hv : v ∈ supp A) :
    Nb (ren g A) (g u) (g v) ↔ Nb A u v := by
  simp only [Nb, mem_ren_iff hg hu hv, mem_ren_iff hg hv hu]

theorem Oriented.ren (o : Oriented A) (hg : Set.InjOn g (supp A)) : Oriented (Seven.ren g A) := by
  intro a b h k
  obtain ⟨⟨u, v⟩, h1, e⟩ := mem_ren.1 h
  simp only [Prod.mk.injEq] at e
  obtain ⟨rfl, rfl⟩ := e
  exact o u v h1 ((mem_ren_iff hg (right_mem_supp h1) (left_mem_supp h1)).1 k)

theorem deg_ren (hg : Set.InjOn g (supp A)) (hv : v ∈ supp A) : deg (ren g A) (g v) = deg A v := by
  rw [deg_eq_sum, deg_eq_sum, ren, Finset.sum_image (injOn_arcs hg)]
  refine Finset.sum_congr rfl fun e he => ?_
  have a : g e.1 = g v ↔ e.1 = v := ⟨fun k => hg (fst_mem_supp he) hv k, fun k => k ▸ rfl⟩
  have b : g e.2 = g v ↔ e.2 = v := ⟨fun k => hg (snd_mem_supp he) hv k, fun k => k ▸ rfl⟩
  simp only [a, b]
omit [DecidableEq V] in
theorem deg_ren_of_not_mem {w : W} (h : w ∉ supp (ren g A)) : deg (ren g A) w = 0 := deg_eq_zero.2 h

theorem Subcubic.ren (d : Subcubic A) (hg : Set.InjOn g (supp A)) : Subcubic (Seven.ren g A) := by
  apply subcubic_of_supp
  intro w hw
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 (supp_ren (g := g) (A := A) ▸ hw)
  rw [deg_ren hg hv]; exact d v

/-- the vertices of A which are sent into a set -/
def pull (g : V → W) (A : Finset (V × V)) (Y : Finset W) : Finset V := (supp A).filter fun v => g v ∈ Y

theorem cut_ren (Y : Finset W) : cut (ren g A) Y = ren g (cut A (pull g A Y)) := by
  ext ⟨a, b⟩
  simp only [mem_cut, mem_ren, Prod.exists, Prod.mk.injEq, pull, Finset.mem_filter]
  constructor
  · rintro ⟨⟨u, v, h, rfl, rfl⟩, k⟩
    exact ⟨u, v, ⟨h, by simpa [left_mem_supp h, right_mem_supp h] using k⟩, rfl, rfl⟩
  · rintro ⟨u, v, ⟨h, k⟩, rfl, rfl⟩
    exact ⟨⟨u, v, h, rfl, rfl⟩, by simpa [left_mem_supp h, right_mem_supp h] using k⟩
theorem image_pull (Y : Finset W) (h : Y ⊆ supp (ren g A)) : (pull g A Y).image g = Y := by
  ext w
  simp only [Finset.mem_image, pull, Finset.mem_filter]
  constructor
  · rintro ⟨v, ⟨_, k⟩, rfl⟩; exact k
  · intro k
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 (supp_ren (g := g) (A := A) ▸ h k)
    exact ⟨v, ⟨hv, k⟩, rfl⟩
theorem card_pull (hg : Set.InjOn g (supp A)) (Y : Finset W) (h : Y ⊆ supp (ren g A)) :
    (pull g A Y).card = Y.card := by
  conv_rhs => rw [← image_pull Y h]
  rw [Finset.card_image_of_injOn (hg.mono (by intro v hv; exact (Finset.mem_filter.1 hv).1))]
theorem pull_subset (Y : Finset W) : pull g A Y ⊆ supp A := Finset.filter_subset _ _

theorem C4C.ren (h : C4C A) (hg : Set.InjOn g (supp A)) : C4C (Seven.ren g A) := by
  have cr : ∀ Y, (cut (Seven.ren g A) Y).card = (cut A (pull g A Y)).card := fun Y => by
    rw [cut_ren, card_ren_sub hg cut_subset]
  refine ⟨h.oriented.ren hg, fun w hw => ?_, fun Y hY hn => ?_, fun Y hY h2 hc => ?_⟩
  · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 (supp_ren (g := g) (A := A) ▸ hw)
    rw [deg_ren hg hv]; exact h.cubic v hv
  · rw [cr]
    refine h.three _ ?_ ?_
    · refine (Finset.ssubset_iff_subset_ne.2 ⟨pull_subset Y, fun e => ?_⟩)
      have := image_pull Y hY.subset
      rw [e, ← supp_ren] at this
      exact hY.ne this.symm
    · obtain ⟨w, hw⟩ := hn
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 (supp_ren (g := g) (A := A) ▸ hY.subset hw)
      exact ⟨v, Finset.mem_filter.2 ⟨hv, hw⟩⟩
  · rw [cr]
    have e := card_pull hg Y hY
    rw [card_supp_ren hg] at hc
    exact h.four _ (pull_subset Y) (e ▸ h2) (e ▸ hc)

theorem Girth5.ren (h : Girth5 A) (hg : Set.InjOn g (supp A)) : Girth5 (Seven.ren g A) := by
  have back : ∀ {a b : W}, Nb (Seven.ren g A) a b → ∃ u v, Nb A u v ∧ g u = a ∧ g v = b := nb_ren.1
  refine ⟨fun a b c p q r => ?_, fun a b c d n m p q r s => ?_⟩
  · obtain ⟨u, v, p1, rfl, rfl⟩ := back p
    obtain ⟨v', w, q1, e, rfl⟩ := back q
    obtain rfl := hg q1.left_mem p1.right_mem e
    rw [nb_ren_iff hg p1.left_mem q1.right_mem] at r
    exact h.three _ _ _ p1 q1 r
  · obtain ⟨u, v, p1, rfl, rfl⟩ := back p
    obtain ⟨v', w, q1, e, rfl⟩ := back q
    obtain rfl := hg q1.left_mem p1.right_mem e
    obtain ⟨w', z, r1, e', rfl⟩ := back r
    obtain rfl := hg r1.left_mem q1.right_mem e'
    rw [nb_ren_iff hg r1.right_mem p1.left_mem] at s
    exact h.four _ _ _ _ (fun e => n (congrArg g e)) (fun e => m (congrArg g e)) p1 q1 r1 s

omit [DecidableEq V] in
/-- maps go back along any renaming -/
theorem qmap_ren {f : W → Fin 7} : QMap (ren g A) f ↔ QMap A (f ∘ g) := by
  constructor
  · exact fun h e he => h _ (map_mem_ren (u := e.1) (v := e.2) he)
  · intro h e he
    obtain ⟨a, ha, rfl⟩ := mem_ren.1 he
    exact h a ha
omit [DecidableEq V] in
theorem Maps.of_ren (h : Maps (ren g A)) : Maps A := by
  obtain ⟨f, hf⟩ := h
  exact ⟨f ∘ g, qmap_ren.1 hf⟩
theorem Maps.ren (h : Maps A) (hg : Set.InjOn g (supp A)) : Maps (Seven.ren g A) := by
  classical
  obtain ⟨f, hf⟩ := h
  refine ⟨fun w => if h : ∃ u ∈ supp A, g u = w then f h.choose else 0,
    qmap_ren.2 (hf.congr fun v hv => ?_)⟩
  show (if h : ∃ u ∈ supp A, g u = g v then f h.choose else 0) = f v
  split_ifs with h'
  · obtain ⟨m, e⟩ := h'.choose_spec
    rw [hg m hv e]
  · exact absurd ⟨v, hv, rfl⟩ h'
theorem maps_ren_iff (hg : Set.InjOn g (supp A)) : Maps (Seven.ren g A) ↔ Maps A := ⟨Maps.of_ren, fun h => h.ren hg⟩

end Ren

section Rev
variable {V : Type*} [DecidableEq V] {A B : Finset (V × V)} {X : Finset V} {u v x y : V}

/-- reverse all arcs -/
def rev (A : Finset (V × V)) : Finset (V × V) := A.image Prod.swap

@[simp] theorem mem_rev {e : V × V} : e ∈ rev A ↔ e.swap ∈ A := by
  simp only [rev, Finset.mem_image]
  exact ⟨fun ⟨a, h, e⟩ => e ▸ h, fun h => ⟨e.swap, h, Prod.swap_swap e⟩⟩
theorem mem_rev' : (u, v) ∈ rev A ↔ (v, u) ∈ A := mem_rev
@[simp] theorem rev_rev : rev (rev A) = A := by ext e; simp
theorem rev_mono (h : A ⊆ B) : rev A ⊆ rev B := Finset.image_subset_image h
@[simp] theorem rev_union : rev (A ∪ B) = rev A ∪ rev B := Finset.image_union _ _
@[simp] theorem rev_singleton : rev {(x, y)} = {(y, x)} := by simp [rev]
@[simp] theorem rev_insert : rev (insert (x, y) A) = insert (y, x) (rev A) := by simp [rev]
@[simp] theorem nb_rev : Nb (rev A) u v ↔ Nb A u v := by simp only [Nb, mem_rev']; tauto
@[simp] theorem sarc_rev {s : Bool} : SArc (rev A) s u v ↔ SArc A (!s) u v := by cases s <;> simp
@[simp] theorem supp_rev : supp (rev A) = supp A := by ext v; simp [mem_supp]
@[simp] theorem nbs_rev : nbs (rev A) v = nbs A v := by ext w; simp
theorem card_rev : (rev A).card = A.card := Finset.card_image_of_injective _ Prod.swap_injective
theorem rev_del : rev (del A X) = del (rev A) X := by ext ⟨a, b⟩; simp; tauto
theorem rev_cut : rev (cut A X) = cut (rev A) X := by ext ⟨a, b⟩; simp; tauto
theorem rev_inside : rev (inside A X) = inside (rev A) X := by ext ⟨a, b⟩; simp; tauto
theorem rev_ren {W : Type*} [DecidableEq W] (g : V → W) : rev (ren g A) = ren g (rev A) := by
  ext ⟨a, b⟩
  simp [ren, rev, and_comm]
  constructor <;> rintro ⟨p, q, ⟨h1, h2⟩, h⟩ <;> exact ⟨q, p, ⟨h2, h1⟩, h⟩
theorem rev_eq_ren_swap {k : ℕ} (g : Fin k → V) (l : List (Fin k × Fin k)) :
    arcsOf g (l.map Prod.swap) = rev (arcsOf g l) := by
  ext ⟨a, b⟩; simp [arcsOf, and_comm]
@[simp] theorem rev_square (s : Bool) (a a' b b' : V) : rev (square s a a' b b') = square (!s) a a' b b' := by
  cases s <;> ext ⟨p, q⟩ <;> simp [square]

@[simp] theorem deg_rev : deg (rev A) v = deg A v := by
  rw [deg_eq_sum, deg_eq_sum, rev, Finset.sum_image (fun a _ b _ h => Prod.swap_injective h)]
  exact Finset.sum_congr rfl fun e _ => by simp [Nat.add_comm]
@[simp] theorem card_cut_rev : (cut (rev A) X).card = (cut A X).card := by rw [← rev_cut, card_rev]

@[simp] theorem oriented_rev : Oriented (rev A) ↔ Oriented A := by
  simp only [Oriented, mem_rev']
  exact ⟨fun h u v a b => h v u a b, fun h u v a b => h v u a b⟩
@[simp] theorem subcubic_rev : Subcubic (rev A) ↔ Subcubic A := by simp [Subcubic]
@[simp] theorem girth5_rev : Girth5 (rev A) ↔ Girth5 A := by
  constructor <;> rintro ⟨a, b⟩ <;> exact ⟨by simpa using a, by simpa using b⟩
theorem C4C.rev (h : C4C A) : C4C (Seven.rev A) :=
  ⟨oriented_rev.2 h.oriented, fun v hv => by rw [deg_rev]; exact h.cubic v (by rwa [supp_rev] at hv),
    fun X hX hn => by rw [card_cut_rev]; exact h.three X (by rwa [supp_rev] at hX) hn,
    fun X hX a b => by rw [card_cut_rev]; exact h.four X (by rwa [supp_rev] at hX) a (by rwa [supp_rev] at b)⟩
@[simp] theorem c4c_rev : C4C (rev A) ↔ C4C A := ⟨fun h => rev_rev (A := A) ▸ h.rev, C4C.rev⟩

theorem qmap_rev {f : V → Fin 7} : QMap (rev A) (fun v => -f v) ↔ QMap A f := by
  simp only [QMap, mem_rev, paley_neg]
  constructor
  · intro h e he; exact h e.swap (by simpa using he)
  · intro h e he; exact h _ he
@[simp] theorem maps_rev : Maps (rev A) ↔ Maps A := by
  constructor
  · rintro ⟨f, h⟩
    refine ⟨fun v => -f v, ?_⟩
    rw [← qmap_rev]; simpa using h
  · rintro ⟨f, h⟩; exact ⟨_, qmap_rev.2 h⟩

theorem Pure.rev {A : Finset (ℕ × ℕ)} {v : ℕ} (h : Pure A v) : Pure (Seven.rev A) v := by
  rcases h with h | h
  · exact Or.inr fun w n => mem_rev'.2 (h w (nb_rev.1 n))
  · exact Or.inl fun w n => mem_rev'.2 (h w (nb_rev.1 n))
@[simp] theorem pure_rev {A : Finset (ℕ × ℕ)} {v : ℕ} : Pure (rev A) v ↔ Pure A v :=
  ⟨fun h => rev_rev (A := A) ▸ h.rev, Pure.rev⟩
@[simp] theorem blocks_rev {A : Finset (ℕ × ℕ)} {v u : ℕ} : Blocks (rev A) v u ↔ Blocks A v u := by
  simp only [Blocks, nb_rev, mem_rev']
  exact and_congr_right fun _ => or_comm

end Rev
end Seven
