module

public import Draft.Parts.Arcs.Calc

@[expose] public section

/-!
# The neighbourhood of a vertex

* `SArc A s v w`: the arc between v and w with the sign s (true: from v to w).
* `Star A v a b c`: v has exactly the three different neighbours a, b, c.
* A vertex of degree three is pure, or it blocks exactly one neighbour.
-/
namespace Seven

section Star
variable {V : Type*} [DecidableEq V] {A B : Finset (V × V)} {X : Finset V} {u v w a b c : V} {s t : Bool}

/-- the arc v → w (sign true) or w → v (sign false) -/
def SArc (A : Finset (V × V)) (s : Bool) (v w : V) : Prop := if s then (v, w) ∈ A else (w, v) ∈ A

instance decidableSArc (A : Finset (V × V)) (s : Bool) (v w : V) : Decidable (SArc A s v w) := by
  unfold SArc; infer_instance

omit [DecidableEq V] in
@[simp] theorem sarc_true : SArc A true v w ↔ (v, w) ∈ A := by simp [SArc]
omit [DecidableEq V] in
@[simp] theorem sarc_false : SArc A false v w ↔ (w, v) ∈ A := by simp [SArc]
omit [DecidableEq V] in
theorem sarc_not : SArc A (!s) v w ↔ SArc A s w v := by cases s <;> simp
omit [DecidableEq V] in
theorem SArc.symm (h : SArc A s v w) : SArc A (!s) w v := sarc_not.2 h
omit [DecidableEq V] in
theorem SArc.nb (h : SArc A s v w) : Nb A v w := by
  cases s
  · exact Or.inr (sarc_false.1 h)
  · exact Or.inl (sarc_true.1 h)
omit [DecidableEq V] in
theorem nb_iff_sarc : Nb A v w ↔ ∃ s, SArc A s v w :=
  ⟨fun h => h.elim (fun h => ⟨true, sarc_true.2 h⟩) fun h => ⟨false, sarc_false.2 h⟩, fun ⟨_, h⟩ => h.nb⟩
omit [DecidableEq V] in
theorem SArc.mono (i : A ⊆ B) (h : SArc A s v w) : SArc B s v w := by
  cases s
  · exact sarc_false.2 (i (sarc_false.1 h))
  · exact sarc_true.2 (i (sarc_true.1 h))
omit [DecidableEq V] in
theorem SArc.unique (o : Oriented A) (h : SArc A s v w) (k : SArc A t v w) : s = t := by
  cases s <;> cases t <;> simp only [sarc_true, sarc_false] at h k
  · rfl
  · exact absurd k (o _ _ h)
  · exact absurd k (o _ _ h)
  · rfl
@[simp] theorem sarc_del : SArc (del A X) s v w ↔ SArc A s v w ∧ v ∉ X ∧ w ∉ X := by
  cases s
  · simp only [sarc_false, mem_del]; tauto
  · simp only [sarc_true, mem_del]

/-- the sign of the arc between two neighbours -/
def dir (A : Finset (V × V)) (v w : V) : Bool := decide ((v, w) ∈ A)
theorem sarc_dir (h : Nb A v w) : SArc A (dir A v w) v w := by
  by_cases k : (v, w) ∈ A
  · simp [dir, k]
  · simpa [dir, k] using h.resolve_left k
theorem SArc.eq_dir (o : Oriented A) (h : SArc A s v w) : s = dir A v w := h.unique o (sarc_dir h.nb)

/-- v has exactly the three different neighbours a, b, c -/
structure Star (A : Finset (V × V)) (v a b c : V) : Prop where
  ab : a ≠ b
  ac : a ≠ c
  bc : b ≠ c
  nb : ∀ w, Nb A v w ↔ w = a ∨ w = b ∨ w = c

omit [DecidableEq V] in
theorem Star.nb₁ (S : Star A v a b c) : Nb A v a := (S.nb a).2 (by simp)
omit [DecidableEq V] in
theorem Star.nb₂ (S : Star A v a b c) : Nb A v b := (S.nb b).2 (by simp)
omit [DecidableEq V] in
theorem Star.nb₃ (S : Star A v a b c) : Nb A v c := (S.nb c).2 (by simp)
omit [DecidableEq V] in
theorem Star.rot (S : Star A v a b c) : Star A v b c a :=
  ⟨S.bc, S.ab.symm, S.ac.symm, fun w => by rw [S.nb]; tauto⟩
omit [DecidableEq V] in
theorem Star.swap (S : Star A v a b c) : Star A v a c b :=
  ⟨S.ac, S.ab, S.bc.symm, fun w => by rw [S.nb]; tauto⟩
omit [DecidableEq V] in
theorem Star.swap₁ (S : Star A v a b c) : Star A v b a c := S.rot.swap
theorem Star.nbs (S : Star A v a b c) : nbs A v = {a, b, c} := by ext w; simp [S.nb]
theorem Star.deg (S : Star A v a b c) (o : Oriented A) : deg A v = 3 := by
  rw [deg_eq_card_nbs o, S.nbs, Finset.card_eq_three]; exact ⟨a, b, c, S.ab, S.ac, S.bc, rfl⟩
theorem Star.mem_supp (S : Star A v a b c) : v ∈ supp A := S.nb₁.left_mem

theorem exists_star (o : Oriented A) (h : deg A v = 3) : ∃ a b c, Star A v a b c := by
  rw [deg_eq_card_nbs o, Finset.card_eq_three] at h
  obtain ⟨a, b, c, ab, ac, bc, e⟩ := h
  exact ⟨a, b, c, ab, ac, bc, fun w => by rw [← mem_nbs, e]; simp⟩

/-- one neighbour is given -/
theorem exists_star₁ (o : Oriented A) (h : deg A v = 3) (n : Nb A v a) : ∃ b c, Star A v a b c := by
  obtain ⟨x, y, z, S⟩ := exists_star o h
  rcases (S.nb a).1 n with rfl | rfl | rfl
  · exact ⟨_, _, S⟩
  · exact ⟨_, _, S.rot⟩
  · exact ⟨_, _, S.rot.rot⟩

/-- two neighbours are given: there is a third one -/
theorem exists_star₂ (o : Oriented A) (h : deg A v = 3) (n : Nb A v a) (m : Nb A v b) (ne : a ≠ b) :
    ∃ c, Star A v a b c := by
  obtain ⟨x, y, S⟩ := exists_star₁ o h n
  rcases (S.nb b).1 m with rfl | rfl | rfl
  · exact absurd rfl ne
  · exact ⟨_, S⟩
  · exact ⟨_, S.swap⟩

/-- three different neighbours are all -/
theorem star_of_three (o : Oriented A) (d : deg A v ≤ 3) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (ha : Nb A v a) (hb : Nb A v b) (hc : Nb A v c) : Star A v a b c := by
  refine ⟨ab, ac, bc, fun w => ?_⟩
  have e : ({a, b, c} : Finset V) = nbs A v := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> simpa
    · rw [← deg_eq_card_nbs o, Finset.card_eq_three.2 ⟨a, b, c, ab, ac, bc, rfl⟩]; exact d
  rw [← mem_nbs, ← e]; simp

/-- a vertex of degree two -/
theorem exists_two (o : Oriented A) (h : deg A v = 2) :
    ∃ a b, a ≠ b ∧ ∀ w, Nb A v w ↔ w = a ∨ w = b := by
  rw [deg_eq_card_nbs o, Finset.card_eq_two] at h
  obtain ⟨a, b, ab, e⟩ := h
  exact ⟨a, b, ab, fun w => by rw [← mem_nbs, e]; simp⟩

/-- two different neighbours of a vertex of degree at most two are all -/
theorem nb_of_two (o : Oriented A) (d : deg A v ≤ 2) (ab : a ≠ b) (ha : Nb A v a) (hb : Nb A v b) (w : V) :
    Nb A v w ↔ w = a ∨ w = b := by
  have e : ({a, b} : Finset V) = nbs A v := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> simpa
    · rw [← deg_eq_card_nbs o, Finset.card_eq_two.2 ⟨a, b, ab, rfl⟩]; exact d
  rw [← mem_nbs, ← e]; simp

omit [DecidableEq V] in
/-- the signs at a vertex with three neighbours: two of them agree -/
theorem Star.signs (S : Star A v a b c) : ∃ r s t, SArc A r v a ∧ SArc A s v b ∧ SArc A t v c := by
  obtain ⟨r, hr⟩ := nb_iff_sarc.1 S.nb₁
  obtain ⟨s, hs⟩ := nb_iff_sarc.1 S.nb₂
  obtain ⟨t, ht⟩ := nb_iff_sarc.1 S.nb₃
  exact ⟨r, s, t, hr, hs, ht⟩

end Star

/-! ### pure and mixed vertices, blocking (names are natural numbers) -/

section Block
variable {A : Finset (ℕ × ℕ)} {u v w a b c : ℕ} {s : Bool}

theorem pure_iff : Pure A v ↔ ∃ s, ∀ w, Nb A v w → SArc A s v w := by
  constructor
  · rintro (h | h)
    · exact ⟨true, fun w k => sarc_true.2 (h w k)⟩
    · exact ⟨false, fun w k => sarc_false.2 (h w k)⟩
  · rintro ⟨s, h⟩
    cases s
    · exact Or.inr fun w k => sarc_false.1 (h w k)
    · exact Or.inl fun w k => sarc_true.1 (h w k)
theorem blocks_iff : Blocks A v u ↔ Nb A v u ∧ ∃ s, ∀ w, w ≠ u → Nb A v w → SArc A s v w := by
  refine and_congr_right fun _ => ?_
  constructor
  · rintro (h | h)
    · exact ⟨true, fun w n k => sarc_true.2 (h w n k)⟩
    · exact ⟨false, fun w n k => sarc_false.2 (h w n k)⟩
  · rintro ⟨s, h⟩
    cases s
    · exact Or.inr fun w n k => sarc_false.1 (h w n k)
    · exact Or.inl fun w n k => sarc_true.1 (h w n k)

theorem Star.pure_iff (S : Star A v a b c) : Pure A v ↔ ∃ s, SArc A s v a ∧ SArc A s v b ∧ SArc A s v c := by
  rw [Seven.pure_iff]
  refine exists_congr fun s => ⟨fun h => ⟨h _ S.nb₁, h _ S.nb₂, h _ S.nb₃⟩, ?_⟩
  rintro ⟨ha, hb, hc⟩ w k
  rcases (S.nb w).1 k with rfl | rfl | rfl <;> assumption

/-- v blocks its first neighbour iff the two other arcs have the same sense -/
theorem Star.blocks_iff (S : Star A v a b c) : Blocks A v a ↔ ∃ s, SArc A s v b ∧ SArc A s v c := by
  rw [Seven.blocks_iff, and_iff_right S.nb₁]
  refine exists_congr fun s => ⟨fun h => ⟨h _ S.ab.symm S.nb₂, h _ S.ac.symm S.nb₃⟩, ?_⟩
  rintro ⟨hb, hc⟩ w n k
  rcases (S.nb w).1 k with rfl | rfl | rfl
  · exact absurd rfl n
  · exact hb
  · exact hc

/-- the first neighbour is smooth iff the two other arcs form a directed path -/
theorem Star.not_blocks_iff (S : Star A v a b c) (o : Oriented A) :
    ¬ Blocks A v a ↔ ∃ s, SArc A s v b ∧ SArc A (!s) v c := by
  rw [S.blocks_iff]
  obtain ⟨_, s, t, _, hs, ht⟩ := S.signs
  constructor
  · intro h
    refine ⟨s, hs, ?_⟩
    have : t = !s := by
      by_contra n
      have e : t = s := by cases s <;> cases t <;> simp_all
      exact h ⟨s, hs, e ▸ ht⟩
    rwa [← this]
  · rintro ⟨r, hr, hr'⟩ ⟨q, hq, hq'⟩
    have e1 := hr.unique o hq
    have e2 := hr'.unique o hq'
    rw [e1] at e2
    cases q <;> simp at e2

theorem Blocks.nb (h : Blocks A v u) : Nb A v u := h.1
theorem Pure.blocks (h : Pure A v) (n : Nb A v u) : Blocks A v u :=
  ⟨n, h.imp (fun k w _ => k w) fun k w _ => k w⟩

/-- a vertex which is not pure has a minority neighbour, the only one which it blocks -/
theorem exists_minority (o : Oriented A) (h : deg A v = 3) (p : ¬ Pure A v) :
    ∃ a b c s, Star A v a b c ∧ SArc A (!s) v a ∧ SArc A s v b ∧ SArc A s v c := by
  obtain ⟨a, b, c, S⟩ := exists_star o h
  obtain ⟨r, s, t, hr, hs, ht⟩ := S.signs
  rw [S.pure_iff] at p
  have key : (r = s ∧ s = t) ∨ (r = !s ∧ s = t) ∨ (s = !t ∧ t = r) ∨ (t = !r ∧ r = s) := by
    cases r <;> cases s <;> cases t <;> simp
  rcases key with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact absurd ⟨_, hr, hs, ht⟩ p
  · exact ⟨_, _, _, _, S, hr, hs, ht⟩
  · exact ⟨_, _, _, _, S.rot, hs, ht, hr⟩
  · exact ⟨_, _, _, _, S.rot.rot, ht, hr, hs⟩

theorem exists_blocks (o : Oriented A) (h : deg A v = 3) : ∃ u, Blocks A v u := by
  by_cases p : Pure A v
  · obtain ⟨a, b, c, S⟩ := exists_star o h
    exact ⟨a, p.blocks S.nb₁⟩
  · obtain ⟨a, b, c, s, S, _, hb, hc⟩ := exists_minority o h p
    exact ⟨a, S.blocks_iff.2 ⟨s, hb, hc⟩⟩

theorem blocks_unique (o : Oriented A) (h : deg A v = 3) (p : ¬ Pure A v) (k : Blocks A v u)
    (l : Blocks A v w) : u = w := by
  by_contra n
  obtain ⟨c, S⟩ := exists_star₂ o h k.nb l.nb n
  obtain ⟨s, hw, hc⟩ := S.blocks_iff.1 k
  obtain ⟨t, hc', hu⟩ := S.rot.blocks_iff.1 l
  have := hc.unique o hc'
  subst this
  exact p (S.pure_iff.2 ⟨_, hu, hw, hc⟩)

end Block
end Seven
