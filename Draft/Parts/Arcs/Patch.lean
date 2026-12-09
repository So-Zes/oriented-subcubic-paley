module

public import Draft.Parts.Arcs.Labels

@[expose] public section

/-!
# Maps, gluing along a vertex set, the patch lemma

* `QMap.patch`: a map of `del A X` and labels on X which respect all arcs that meet X give a map of A.
* `QMap.extend`, `QMap.extend_blocks`: the same for one vertex.
* `Patch`: X is the image of an injective `Fin k → V`, with a list of inner edges and a list of spokes.
* `maps_of_bridge`, `maps_of_two_cut`: cuts with one or two arcs.
-/
namespace Seven

section Patch
variable {V : Type*} [DecidableEq V] {A B : Finset (V × V)} {X : Finset V} {u v w a b c x y : V}
  {f g : V → Fin 7} {s : Bool}

/-! ### maps -/

omit [DecidableEq V] in
theorem QMap.mono (i : A ⊆ B) (h : QMap B f) : QMap A f := fun e he => h e (i he)
omit [DecidableEq V] in
theorem Maps.mono (i : A ⊆ B) (h : Maps B) : Maps A := h.imp fun _ h => h.mono i
omit [DecidableEq V] in
theorem qmap_empty : QMap (∅ : Finset (V × V)) f := fun e he => by simp at he
omit [DecidableEq V] in
theorem maps_empty : Maps (∅ : Finset (V × V)) := ⟨fun _ => 0, qmap_empty⟩
@[simp] theorem qmap_union : QMap (A ∪ B) f ↔ QMap A f ∧ QMap B f := Finset.forall_mem_union
omit [DecidableEq V] in
@[simp] theorem qmap_singleton : QMap {(x, y)} f ↔ paley (f x) (f y) := by simp [QMap]
@[simp] theorem qmap_insert : QMap (insert (x, y) A) f ↔ paley (f x) (f y) ∧ QMap A f := by
  rw [Finset.insert_eq, qmap_union, qmap_singleton]
omit [DecidableEq V] in
theorem QMap.arc (h : QMap A f) (k : (u, v) ∈ A) : paley (f u) (f v) := h _ k
omit [DecidableEq V] in
theorem QMap.sarc (h : QMap A f) (k : SArc A s u v) : incident s (f u) (f v) := by
  cases s
  · exact incident_false.2 (h.arc (sarc_false.1 k))
  · exact incident_true.2 (h.arc (sarc_true.1 k))
omit [DecidableEq V] in
theorem QMap.ne (h : QMap A f) (k : Nb A u v) : f u ≠ f v := by
  obtain ⟨s, k⟩ := nb_iff_sarc.1 k; exact incident_ne (h.sarc k)
omit [DecidableEq V] in
theorem qmap_iff_sarc : QMap A f ↔ ∀ u v s, SArc A s u v → incident s (f u) (f v) :=
  ⟨fun h _ _ _ k => h.sarc k, fun h e he => incident_true.1 (h e.1 e.2 true (sarc_true.2 he))⟩
theorem QMap.congr (h : QMap A f) (k : ∀ v ∈ supp A, g v = f v) : QMap A g := fun e he => by
  rw [k _ (fst_mem_supp he), k _ (snd_mem_supp he)]; exact h e he
omit [DecidableEq V] in
theorem QMap.aut {σ : Fin 7 → Fin 7} (hσ : Aut σ) (h : QMap A f) : QMap A (σ ∘ f) := fun e he => hσ _ _ (h e he)
omit [DecidableEq V] in
/-- one arc can be given any labels -/
theorem Maps.normalise (h : Maps A) (k : SArc A s u v) {p q : Fin 7} (pq : incident s p q) :
    ∃ f, QMap A f ∧ f u = p ∧ f v = q := by
  obtain ⟨f, h⟩ := h
  obtain ⟨σ, hσ, hu, hv⟩ := exists_aut_incident (h.sarc k) pq
  exact ⟨σ ∘ f, h.aut hσ, hu, hv⟩
omit [DecidableEq V] in
/-- one vertex can be given any label -/
theorem Maps.normalise₁ (h : Maps A) (u : V) (p : Fin 7) : ∃ f, QMap A f ∧ f u = p := by
  obtain ⟨f, h⟩ := h
  obtain ⟨σ, hσ, hu⟩ := exists_aut_label (f u) p
  exact ⟨σ ∘ f, h.aut hσ, hu⟩

/-! ### gluing along a vertex set -/

/-- The patch lemma: f colours what is outside X, g colours X. -/
theorem QMap.patch (hf : QMap (del A X) f) (hg : QMap (inside A X) g)
    (hc : ∀ u ∈ X, ∀ w, w ∉ X → ∀ s, SArc A s u w → incident s (g u) (f w)) :
    QMap A fun v => if v ∈ X then g v else f v := by
  rintro ⟨u, w⟩ h
  by_cases hu : u ∈ X <;> by_cases hw : w ∈ X <;> simp only [hu, hw, ↓reduceIte]
  · exact hg (u, w) (mem_inside.2 ⟨h, hu, hw⟩)
  · exact incident_true.1 (hc u hu w hw true (sarc_true.2 h))
  · exact incident_false.1 (hc w hw u hu false (sarc_false.2 h))
  · exact hf (u, w) (mem_del.2 ⟨h, hu, hw⟩)
/-- the same for a larger graph which contains all arcs of `del A X` -/
theorem maps_patch (hf : QMap B f) (i : del A X ⊆ B) (hg : QMap (inside A X) g)
    (hc : ∀ u ∈ X, ∀ w, w ∉ X → ∀ s, SArc A s u w → incident s (g u) (f w)) : Maps A :=
  ⟨_, (hf.mono i).patch hg hc⟩

/-- two maps which agree on the common vertices -/
theorem QMap.glue (hf : QMap A f) (hg : QMap B g) (h : ∀ v ∈ supp A, v ∈ supp B → f v = g v) :
    ∃ k, QMap (A ∪ B) k ∧ (∀ v ∈ supp A, k v = f v) ∧ ∀ v ∈ supp B, k v = g v := by
  have p : ∀ v ∈ supp A, (if v ∈ supp A then f v else g v) = f v := fun v hv => ite_eq_left hv
  have q : ∀ v ∈ supp B, (if v ∈ supp A then f v else g v) = g v := fun v hv => by
    by_cases k : v ∈ supp A
    · rw [ite_eq_left k]; exact h v k hv
    · exact ite_eq_right k
  exact ⟨_, qmap_union.2 ⟨hf.congr p, hg.congr q⟩, p, q⟩
theorem Maps.union_disjoint (hA : Maps A) (hB : Maps B) (d : Disjoint (supp A) (supp B)) : Maps (A ∪ B) := by
  obtain ⟨f, hf⟩ := hA
  obtain ⟨g, hg⟩ := hB
  obtain ⟨k, hk, _⟩ := hf.glue hg fun v a b => absurd b (Finset.disjoint_left.1 d a)
  exact ⟨k, hk⟩
/-- gluing at a vertex -/
theorem Maps.union_vertex (hA : Maps A) (hB : Maps B) (d : ∀ v ∈ supp A, v ∈ supp B → v = x) : Maps (A ∪ B) := by
  obtain ⟨f, hf⟩ := hA
  obtain ⟨g, hg, e⟩ := hB.normalise₁ x (f x)
  obtain ⟨k, hk, _⟩ := hf.glue hg fun v a b => by rw [d v a b, e]
  exact ⟨k, hk⟩
/-- gluing at an arc which is in both graphs with the same sense -/
theorem Maps.union_arc (hA : Maps A) (hB : Maps B) (d : ∀ v ∈ supp A, v ∈ supp B → v = x ∨ v = y)
    (a : SArc A s x y) (b : SArc B s x y) : Maps (A ∪ B) := by
  obtain ⟨f, hf⟩ := hA
  obtain ⟨g, hg, ex, ey⟩ := hB.normalise b (hf.sarc a)
  obtain ⟨k, hk, _⟩ := hf.glue hg fun v a b => by rcases d v a b with rfl | rfl <;> simp [ex, ey]
  exact ⟨k, hk⟩

/-- no arc or one arc between X and the rest -/
theorem maps_of_bridge (h : Maps (inside A X)) (k : Maps (del A X)) (c : (cut A X).card ≤ 1) : Maps A := by
  obtain ⟨g, hg⟩ := h
  by_cases ex : ∃ u ∈ X, ∃ w, w ∉ X ∧ Nb A u w
  · obtain ⟨u, hu, w, hw, n⟩ := ex
    obtain ⟨s, n⟩ := nb_iff_sarc.1 n
    obtain ⟨p, hp⟩ := exists_next s (g u)
    obtain ⟨f, hf, rfl⟩ := k.normalise₁ w p
    refine ⟨_, hf.patch hg fun u' hu' w' hw' t m => ?_⟩
    have one := Finset.card_le_one.1 c
    have : s = t ∧ u = u' ∧ w = w' := by
      cases s <;> cases t <;> simp only [sarc_true, sarc_false] at n m
      · have := one _ (mem_cut.2 ⟨n, by simp [hu, hw]⟩) _ (mem_cut.2 ⟨m, by simp [hu', hw']⟩)
        simp only [Prod.mk.injEq] at this; exact ⟨rfl, this.2, this.1⟩
      · have := one _ (mem_cut.2 ⟨n, by simp [hu, hw]⟩) _ (mem_cut.2 ⟨m, by simp [hu', hw']⟩)
        simp only [Prod.mk.injEq] at this; exact absurd (this.1 ▸ hu') hw
      · have := one _ (mem_cut.2 ⟨n, by simp [hu, hw]⟩) _ (mem_cut.2 ⟨m, by simp [hu', hw']⟩)
        simp only [Prod.mk.injEq] at this; exact absurd (this.1 ▸ hu) hw'
      · have := one _ (mem_cut.2 ⟨n, by simp [hu, hw]⟩) _ (mem_cut.2 ⟨m, by simp [hu', hw']⟩)
        simp only [Prod.mk.injEq] at this; exact ⟨rfl, this.1, this.2⟩
    obtain ⟨rfl, rfl, rfl⟩ := this
    exact hp
  · obtain ⟨f, hf⟩ := k
    exact ⟨_, hf.patch hg fun u hu w hw s m => absurd ⟨u, hu, w, hw, m.nb⟩ ex⟩

/-- Two arcs between X and the rest: x, x' are their ends in X, y, y' the other ends.  If one side has a map with
different labels at its ends, or the arcs have the same sense (seen from X), the maps of the sides fit. -/
theorem maps_of_two_cut {x x' y y' : V} {s t : Bool} (hg : QMap (inside A X) g) (hf : QMap (del A X) f)
    (c : ∀ u ∈ X, ∀ w, w ∉ X → ∀ r, SArc A r u w → (r = s ∧ u = x ∧ w = y) ∨ (r = t ∧ u = x' ∧ w = y'))
    (h : g x ≠ g x' ∨ s = t ∨ f y ≠ f y') : Maps A := by
  obtain ⟨σ, hσ, p, q⟩ := exists_aut_pair (g x) (g x') (f y) (f y') s t h
  refine ⟨_, (hf.aut hσ).patch hg fun u hu w hw r m => ?_⟩
  rcases c u hu w hw r m with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact p
  · exact q

/-! ### one vertex -/

/-- Colour one more vertex v: f colours the graph without v and X, and the label p respects the arcs from v to
vertices outside X. -/
theorem QMap.extend (hf : QMap (del A (insert v X)) f) (hv : ¬ Nb A v v) (p : Fin 7)
    (h : ∀ w s, w ∉ X → SArc A s v w → incident s p (f w)) : QMap (del A X) (Function.update f v p) := by
  rw [qmap_iff_sarc]
  intro u w s m
  rw [sarc_del] at m
  by_cases hu : u = v
  · subst hu
    have hw : w ≠ u := by rintro rfl; exact hv m.1.nb
    rw [Function.update_self, Function.update_of_ne hw]
    exact h w s m.2.2 m.1
  · by_cases hw : w = v
    · subst hw
      rw [Function.update_self, Function.update_of_ne hu]
      exact incident_not.1 (h u (!s) m.2.1 m.1.symm)
    · rw [Function.update_of_ne hu, Function.update_of_ne hw]
      exact hf.sarc (sarc_del.2 ⟨m.1, by simp [hu, m.2.1], by simp [hw, m.2.2]⟩)
/-- the same for the last vertex -/
theorem QMap.extend_last (hf : QMap (del A {v}) f) (hv : ¬ Nb A v v) (p : Fin 7)
    (h : ∀ w s, SArc A s v w → incident s p (f w)) : QMap A (Function.update f v p) := by
  have := QMap.extend (X := ∅) (A := A) (v := v) (by simpa using hf) hv p fun w s _ => h w s
  simpa using this

/-- If the coloured neighbours of v carry at most two labels and all arcs to them have the same sense, v can be
coloured. -/
theorem QMap.extend_same (hf : QMap (del A (insert v X)) f) (hv : ¬ Nb A v v) (s : Bool) (p q : Fin 7)
    (hs : ∀ w, w ∉ X → Nb A v w → SArc A s v w) (hp : ∀ w, w ∉ X → Nb A v w → f w = p ∨ f w = q)
    (o : Oriented A) : ∃ r, QMap (del A X) (Function.update f v r) := by
  obtain ⟨r, h, k⟩ := exists_common' s p q
  refine ⟨r, hf.extend hv r fun w t hw m => ?_⟩
  rw [m.unique o (hs w hw m.nb)]
  rcases hp w hw m.nb with e | e <;> rw [e] <;> assumption

end Patch

section Block
variable {A : Finset (ℕ × ℕ)} {X : Finset ℕ} {f : ℕ → Fin 7} {u v : ℕ}

/-- v blocks a vertex u that is coloured later: v can be coloured now. -/
theorem QMap.extend_blocks (hf : QMap (del A (insert v X)) f) (o : Oriented A) (d : deg A v = 3)
    (hu : u ∈ X) (b : Blocks A v u) : ∃ r, QMap (del A X) (Function.update f v r) := by
  obtain ⟨b', c', S⟩ := exists_star₁ o d b.nb
  obtain ⟨s, hb, hc⟩ := S.blocks_iff.1 b
  have key : ∀ w, w ∉ X → Nb A v w → w = b' ∨ w = c' := fun w hw n => by
    rcases (S.nb w).1 n with rfl | h | h
    · exact absurd hu hw
    · exact Or.inl h
    · exact Or.inr h
  refine hf.extend_same o.not_nb_self s (f b') (f c') (fun w hw n => ?_) (fun w hw n => ?_) o
  · rcases key w hw n with rfl | rfl <;> assumption
  · rcases key w hw n with rfl | rfl <;> simp

end Block

/-! ### explicit patches -/

section Explicit
variable {V : Type*} [DecidableEq V] {A B : Finset (V × V)} {k m : ℕ}

/-- The vertices `x i` are different and different from all `p j`.  Every neighbour of `x i` is an `x j` such that
the pair i, j is in the list `inner` (in one of the two orders), or it is a `p j` with (i, j) in the list `spokes`. -/
structure Patch (A : Finset (V × V)) (x : Fin k → V) (p : Fin m → V) (inner : List (Fin k × Fin k))
    (spokes : List (Fin k × Fin m)) : Prop where
  inj : Function.Injective x
  outer : ∀ i j, p j ≠ x i
  nb : ∀ i w, Nb A (x i) w →
    (∃ j, w = x j ∧ ((i, j) ∈ inner ∨ (j, i) ∈ inner)) ∨ ∃ j, w = p j ∧ (i, j) ∈ spokes

/-- the vertex set of a patch -/
def range (x : Fin k → V) : Finset V := Finset.univ.image x
@[simp] theorem mem_range {x : Fin k → V} {v : V} : v ∈ range x ↔ ∃ i, x i = v := by simp [range]

/-- The patch lemma for explicit patches: `f` colours a graph that contains `del A (range x)`, and `g` gives labels
to the numbers of the patch vertices.  The condition on g is the conclusion of a kernel table. -/
theorem Patch.maps {x : Fin k → V} {p : Fin m → V} {inner : List (Fin k × Fin k)} {spokes : List (Fin k × Fin m)}
    (P : Patch A x p inner spokes) {f : V → Fin 7} (hf : QMap B f) (i : del A (range x) ⊆ B) (g : Fin k → Fin 7)
    (hi : ∀ e ∈ inner, ∀ s, SArc A s (x e.1) (x e.2) → incident s (g e.1) (g e.2))
    (hs : ∀ e ∈ spokes, ∀ s, SArc A s (x e.1) (p e.2) → incident s (g e.1) (f (p e.2))) : Maps A := by
  classical
  let h : V → Fin 7 := fun v => if e : ∃ i, x i = v then g e.choose else 0
  have hh : ∀ i, h (x i) = g i := fun i => by
    have e : ∃ j, x j = x i := ⟨i, rfl⟩
    simp only [h, dite_eq_left e]
    rw [P.inj e.choose_spec]
  refine maps_patch (g := h) hf i ?_ ?_
  · rw [qmap_iff_sarc]
    intro u w s n
    obtain ⟨n', hu, hw⟩ := nb_inside.1 n.nb
    obtain ⟨i, rfl⟩ := mem_range.1 hu
    obtain ⟨j, rfl⟩ := mem_range.1 hw
    have n := n.mono inside_subset
    rw [hh, hh]
    rcases P.nb i _ n' with ⟨j', e, l | l⟩ | ⟨j', e, _⟩
    · rw [P.inj e]; rw [e] at n; exact hi _ l s n
    · rw [P.inj e]; rw [e] at n; exact incident_not.1 (hi _ l (!s) n.symm)
    · exact absurd e.symm (P.outer j j')
  · intro u hu w hw s n
    obtain ⟨i, rfl⟩ := mem_range.1 hu
    rw [hh]
    rcases P.nb i w n.nb with ⟨j, rfl, _⟩ | ⟨j, rfl, l⟩
    · exact absurd (mem_range.2 ⟨j, rfl⟩) hw
    · exact hs _ l s n

/-- the same with the signs read from the graph; `dir A u v` is the sign of the arc between u and v -/
theorem Patch.maps_dir {x : Fin k → V} {p : Fin m → V} {inner : List (Fin k × Fin k)}
    {spokes : List (Fin k × Fin m)} (P : Patch A x p inner spokes) (o : Oriented A) {f : V → Fin 7}
    (hf : QMap B f) (i : del A (range x) ⊆ B) (g : Fin k → Fin 7)
    (hi : ∀ e ∈ inner, incident (dir A (x e.1) (x e.2)) (g e.1) (g e.2))
    (hs : ∀ e ∈ spokes, incident (dir A (x e.1) (p e.2)) (g e.1) (f (p e.2))) : Maps A :=
  P.maps hf i g (fun e he s n => by rw [n.eq_dir o]; exact hi e he)
    fun e he s n => by rw [n.eq_dir o]; exact hs e he

/-- The same for a table over bit masks: bit number n of t is the sense of the n-th edge (inner edges first). -/
theorem Patch.maps_table {x : Fin k → V} {p : Fin m → V} {inner : List (Fin k × Fin k)}
    {spokes : List (Fin k × Fin m)} (P : Patch A x p inner spokes) (o : Oriented A) {f : V → Fin 7}
    (hf : QMap B f) (i : del A (range x) ⊆ B)
    (table : ∀ t : ℕ → Bool, (∀ n (h : n < inner.length), t n = dir A (x inner[n].1) (x inner[n].2)) →
      (∀ n (h : n < spokes.length), t (inner.length + n) = dir A (x spokes[n].1) (p spokes[n].2)) →
      ∃ g : Fin k → Fin 7, (∀ n (h : n < inner.length), incident (t n) (g inner[n].1) (g inner[n].2)) ∧
        ∀ n (h : n < spokes.length), incident (t (inner.length + n)) (g spokes[n].1) (f (p spokes[n].2))) :
    Maps A := by
  let t : ℕ → Bool := fun n =>
    if h : n < inner.length then dir A (x inner[n].1) (x inner[n].2)
    else if h : n - inner.length < spokes.length then
      dir A (x spokes[n - inner.length].1) (p spokes[n - inner.length].2) else true
  have h₁ : ∀ n (h : n < inner.length), t n = dir A (x inner[n].1) (x inner[n].2) := fun n h => dite_eq_left h
  have h₂ : ∀ n (h : n < spokes.length), t (inner.length + n) = dir A (x spokes[n].1) (p spokes[n].2) :=
    fun n h => by simp [t, h]
  obtain ⟨g, hi, hs⟩ := table t h₁ h₂
  refine P.maps_dir o hf i g (fun e he => ?_) fun e he => ?_
  · obtain ⟨n, h, rfl⟩ := List.mem_iff_getElem.1 he
    rw [← h₁ n h]; exact hi n h
  · obtain ⟨n, h, rfl⟩ := List.mem_iff_getElem.1 he
    rw [← h₂ n h]; exact hs n h

omit [DecidableEq V] in
/-- A patch from the stars of its vertices: `N i` are the three neighbours of number i, `.inl j` is the patch vertex
j and `.inr j` the outer neighbour j.  The last two conditions are decidable for concrete data. -/
theorem patch_of_stars {x : Fin k → V} {p : Fin m → V} (inj : Function.Injective x) (outer : ∀ i j, p j ≠ x i)
    (N : Fin k → (Fin k ⊕ Fin m) × (Fin k ⊕ Fin m) × (Fin k ⊕ Fin m))
    (star : ∀ i, Star A (x i) (Sum.elim x p (N i).1) (Sum.elim x p (N i).2.1) (Sum.elim x p (N i).2.2))
    {inner : List (Fin k × Fin k)} {spokes : List (Fin k × Fin m)}
    (hi : ∀ i j, (N i).1 = .inl j ∨ (N i).2.1 = .inl j ∨ (N i).2.2 = .inl j → (i, j) ∈ inner ∨ (j, i) ∈ inner)
    (hs : ∀ i j, (N i).1 = .inr j ∨ (N i).2.1 = .inr j ∨ (N i).2.2 = .inr j → (i, j) ∈ spokes) :
    Patch A x p inner spokes := by
  refine ⟨inj, outer, fun i w n => ?_⟩
  have key : ∀ q, (N i).1 = q ∨ (N i).2.1 = q ∨ (N i).2.2 = q → w = Sum.elim x p q →
      (∃ j, w = x j ∧ ((i, j) ∈ inner ∨ (j, i) ∈ inner)) ∨ ∃ j, w = p j ∧ (i, j) ∈ spokes := by
    rintro (j | j) h e
    · exact Or.inl ⟨j, e, hi i j h⟩
    · exact Or.inr ⟨j, e, hs i j h⟩
  rcases ((star i).nb w).1 n with e | e | e
  · exact key _ (Or.inl rfl) e
  · exact key _ (Or.inr (Or.inl rfl)) e
  · exact key _ (Or.inr (Or.inr rfl)) e

end Explicit
end Seven
