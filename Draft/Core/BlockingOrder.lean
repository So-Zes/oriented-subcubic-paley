module

public import Draft.Parts.Arcs.Patch

@[expose] public section

/-!
# Restoring a path of blocking vertices

After the first vertex of a patch receives a prescribed exterior colour, each
vertex of the remaining path blocks a later vertex.  Its two already coloured
neighbours therefore have the same incidence direction.  At the final pure
vertex the first and the exterior neighbour agree in colour.
-/

namespace Seven

variable {A : Finset (ℕ × ℕ)} {f : ℕ → Fin 7}

/-- At each step at least one blocked neighbour belongs to the uncoloured set.
The set `X` is left untouched throughout the restoration. -/
def BlockingOrder (A : Finset (ℕ × ℕ)) (X : Finset ℕ) : List ℕ → Prop
  | [] => True
  | v :: tail =>
    (∃ u ∈ X ∪ tail.toFinset, Blocks A v u) ∧ BlockingOrder A X tail

/-- A path of blocking arcs ending at an uncoloured vertex supplies an order. -/
theorem blockingOrder_of_chain {path : List ℕ} {p : ℕ}
    (chain : (path ++ [p]).IsChain (Blocks A)) : BlockingOrder A {p} path := by
  induction path with
  | nil => trivial
  | cons v tail ih =>
    refine ⟨?_, ih (List.isChain_cons.1 chain).2⟩
    cases tail with
    | nil => exact ⟨p, by simp, (List.isChain_cons_cons.1 chain).1⟩
    | cons w rest => exact ⟨w, by simp, (List.isChain_cons_cons.1 chain).1⟩

/-- Restore the specified vertices and preserve the original labels everywhere
outside the list, even at vertices that no longer meet any exterior arc. -/
theorem BlockingOrder.extend {X : Finset ℕ} {path : List ℕ}
    (order : BlockingOrder A X path) (o : Oriented A)
    (cubic : ∀ v ∈ supp A, deg A v = 3) (hf : QMap (del A (X ∪ path.toFinset)) f) :
    ∃ g, QMap (del A X) g ∧ ∀ v, v ∉ path → g v = f v := by
  induction path generalizing f with
  | nil => exact ⟨f, by simpa using hf, fun _ _ => rfl⟩
  | cons v tail ih =>
    obtain ⟨⟨u, hu, block⟩, next⟩ := order
    have hf' : QMap (del A (insert v (X ∪ tail.toFinset))) f := by
      simpa only [List.toFinset_cons, Finset.union_insert] using hf
    obtain ⟨colour, hcolour⟩ := hf'.extend_blocks o (cubic v block.nb.left_mem) hu block
    obtain ⟨g, hg, kept⟩ := ih next hcolour
    refine ⟨g, hg, fun w hw => ?_⟩
    simp only [List.mem_cons, not_or] at hw
    rw [kept w hw.2, Function.update_of_ne hw.1]

/-- Colour the last pure vertex when two of its neighbours have the same colour. -/
theorem QMap.close_pure_pair {p a b : ℕ} (hf : QMap (del A {p}) f)
    (o : Oriented A) (dp : deg A p = 3) (hp : Pure A p)
    (pa : Nb A p a) (pb : Nb A p b) (ab : a ≠ b) (eq : f a = f b) :
    ∃ r, QMap A (Function.update f p r) := by
  obtain ⟨w, star⟩ := exists_star₂ o dp pa pb ab
  obtain ⟨s, hs⟩ := pure_iff.1 hp
  have hf' : QMap (del A (insert p ∅)) f := by simpa using hf
  have labels (x : ℕ) (n : Nb A p x) : f x = f b ∨ f x = f w := by
    rcases (star.nb x).1 n with rfl | rfl | rfl
    · exact Or.inl eq
    · exact Or.inl rfl
    · exact Or.inr rfl
  obtain ⟨r, hr⟩ := hf'.extend_same o.not_nb_self s (f b) (f w)
    (fun x _ n => hs x n) (fun x _ n => labels x n) o
  exact ⟨r, by simpa using hr⟩

/-- Pin `a` to the label of `b`, restore the path, and close at their common
pure neighbour `p`.  Chords between path vertices are allowed. This applies to
the blocking cycle in Theorem 8.1 and to the path in Lemma 10.1. -/
theorem extend_pinned_blocking_path {p a b : ℕ} {path : List ℕ}
    (o : Oriented A) (cubic : ∀ v ∈ supp A, deg A v = 3)
    (hp : Pure A p) (pa : Nb A p a) (pb : Nb A p b) (ab : a ≠ b)
    (ha : a ∉ path) (hb : b ∉ path) (chain : (path ++ [p]).IsChain (Blocks A))
    (hf : QMap (del A (insert a ({p} ∪ path.toFinset))) f)
    (pin : ∀ w s, w ∉ {p} ∪ path.toFinset → SArc A s a w → incident s (f b) (f w)) :
    ∃ g, QMap A g ∧ g a = f b ∧
      ∀ v, v ∉ insert a ({p} ∪ path.toFinset) → g v = f v := by
  have coloured := hf.extend o.not_nb_self (f b) pin
  obtain ⟨g, hg, kept⟩ := (blockingOrder_of_chain chain).extend o cubic coloured
  have ga : g a = f b := by rw [kept a ha, Function.update_self]
  have gb : g b = f b := by rw [kept b hb, Function.update_of_ne ab.symm]
  obtain ⟨r, hr⟩ := hg.close_pure_pair o (cubic p pa.left_mem) hp pa pb ab (ga.trans gb.symm)
  refine ⟨Function.update g p r, hr, ?_, fun v hv => ?_⟩
  · rwa [Function.update_of_ne (o.ne_of_nb pa).symm]
  · simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton, List.mem_toFinset,
      not_or] at hv
    rw [Function.update_of_ne hv.2.1, kept v hv.2.2, Function.update_of_ne hv.1]

/-- When the other two neighbours of `a` are inside the patch, checking the
prescribed colour at `a` requires at most the single incidence at `w`. -/
theorem maps_of_pinned_blocking_path {p a b first w : ℕ} {path : List ℕ}
    (o : Oriented A) (cubic : ∀ v ∈ supp A, deg A v = 3)
    (hp : Pure A p) (pb : Nb A p b) (star : Star A a p first w) (ab : a ≠ b)
    (ha : a ∉ path) (hb : b ∉ path) (hfirst : first ∈ path)
    (chain : (path ++ [p]).IsChain (Blocks A))
    (hf : QMap (del A (insert a ({p} ∪ path.toFinset))) f)
    (pin : w ∉ {p} ∪ path.toFinset → incident (dir A a w) (f b) (f w)) : Maps A := by
  have compat (v : ℕ) (s : Bool) (hv : v ∉ {p} ∪ path.toFinset) (h : SArc A s a v) :
      incident s (f b) (f v) := by
    rcases (star.nb v).1 h.nb with rfl | rfl | rfl
    · exact False.elim (hv (by simp))
    · exact False.elim (hv (by simp [hfirst]))
    · rw [h.eq_dir o]
      exact pin hv
  obtain ⟨g, hg, _⟩ := extend_pinned_blocking_path o cubic hp star.nb₁.symm pb ab ha hb chain hf compat
  exact ⟨g, hg⟩

end Seven
