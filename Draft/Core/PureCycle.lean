module

public import Draft.Core.ArcRequest
public import Draft.Core.BlockingOrder

@[expose] public section

/-!
# Pure vertices on almost-blocking cycles

Consider a simple cycle through a pure vertex `p`. Its first two edges need
only be adjacencies. Each subsequent vertex blocks its successor, including
the last vertex, which blocks `p`. In a shortest cycle of this kind the third
neighbours of the first two vertices are exterior. Girth gives a legal
one-arc request between them, and the pinned path can then be restored.
-/

namespace Seven

variable {G : Finset (ℕ × ℕ)} {p a : ℕ} {path : List ℕ}

/-- The cycle is `p, a, path, p`. The path is nonempty, so the cycle has at
least three edges. The first two adjacencies carry no blocking hypothesis. -/
structure BlockingReturn (G : Finset (ℕ × ℕ)) (p a : ℕ) (path : List ℕ) : Prop where
  nodes : (p :: a :: path).Nodup
  start : Nb G p a
  first : ∃ x rest, path = x :: rest ∧ Nb G a x
  back : (path ++ [p]).IsChain (Blocks G)

namespace BlockingReturn

private theorem suffix_chain (walk : BlockingReturn G p a path) {pre suf : List ℕ}
    (split : path = pre ++ suf) : (suf ++ [p]).IsChain (Blocks G) := by
  apply List.IsChain.right_of_append (l₁ := pre)
  simpa only [split, List.append_assoc] using walk.back

/-- A chord from the root to a vertex other than the final predecessor skips
the prefix. The blocking arc after the chord supplies the second adjacency. -/
private theorem root_shortcut (walk : BlockingReturn G p a path) {pre rest : List ℕ}
    {b v : ℕ} (split : path = pre ++ b :: v :: rest) (pb : Nb G p b) :
    BlockingReturn G p b (v :: rest) := by
  have sub : (b :: v :: rest).Sublist path := split ▸ List.sublist_append_right _ _
  have chain := walk.suffix_chain split
  exact ⟨walk.nodes.sublist ((sub.cons a).cons_cons p), pb,
    ⟨v, rest, rfl, (List.isChain_cons_cons.1 chain).1.nb⟩, (List.isChain_cons.1 chain).2⟩

/-- A chord from the first vertex also permits skipping the path prefix. -/
private theorem first_shortcut (walk : BlockingReturn G p a path) {pre rest : List ℕ}
    {w : ℕ} (split : path = pre ++ w :: rest) (aw : Nb G a w) :
    BlockingReturn G p a (w :: rest) := by
  have sub : (w :: rest).Sublist path := split ▸ List.sublist_append_right _ _
  exact ⟨walk.nodes.sublist ((sub.cons_cons a).cons_cons p), walk.start,
    ⟨w, rest, rfl, aw⟩, walk.suffix_chain split⟩

theorem support (walk : BlockingReturn G p a path) :
    insert a ({p} ∪ path.toFinset) ⊆ supp G := by
  have inside := List.IsChain.backwards_concat_induction (fun v => v ∈ supp G) path
    walk.back (fun {_ _} edge _ => edge.nb.left_mem) walk.start.left_mem
  intro v hv
  simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton, List.mem_toFinset] at hv
  rcases hv with rfl | rfl | h
  · exact walk.start.right_mem
  · exact walk.start.left_mem
  · exact inside v h

end BlockingReturn

private theorem smallest_return_maps {n : ℕ} (failure : CoreFailure n G)
    (theoremS : Stmt.ObstructionTheorem) (ends : ShortAfterErase) (girth : Girth5 G)
    (pure : Pure G p) (walk : BlockingReturn G p a path)
    (least : ∀ a' path', BlockingReturn G p a' path' → path.length ≤ path'.length) : Maps G := by
  obtain ⟨x, rest, head, ax⟩ := walk.first
  have nonempty : path ≠ [] := by simp [head]
  obtain ⟨preLast, last, ending⟩ := (List.eq_nil_or_concat' path).resolve_left nonempty
  have last_in : last ∈ path := by simp [ending]
  have back := walk.suffix_chain ending
  have last_p : Blocks G last p := (List.isChain_cons_cons.1 back).1
  have a_out := (List.nodup_cons.1 (List.nodup_cons.1 walk.nodes).2).1
  have p_out := (List.nodup_cons.1 walk.nodes).1
  have a_last : a ≠ last := by rintro rfl; exact a_out last_in
  have p_x : p ≠ x := by rintro rfl; exact p_out (by simp [head])
  have o := failure.graph.oriented
  have cubic := failure.graph.cubic
  obtain ⟨b, pb⟩ := exists_star₂ o (cubic p walk.start.left_mem) walk.start last_p.nb.symm a_last
  obtain ⟨w, aw⟩ := exists_star₂ o (cubic a walk.start.right_mem) walk.start.symm ax p_x
  have b_out : b ∉ path := by
    intro member
    obtain ⟨pre, tail, split⟩ := List.mem_iff_append.1 member
    cases tail with
    | nil =>
      have same := congrArg List.getLast? (ending.symm.trans split)
      exact pb.bc (by simpa using same)
    | cons v vs =>
      have bound := least b (v :: vs) (walk.root_shortcut split pb.nb₃)
      simp only [split, List.length_append, List.length_cons] at bound
      omega
  have w_out : w ∉ path := by
    intro member
    obtain ⟨pre, tail, split⟩ := List.mem_iff_append.1 member
    have bound := least a (w :: tail) (walk.first_shortcut split aw.nb₃)
    cases pre with
    | nil =>
      exact aw.bc (List.cons.inj (head.symm.trans split)).1
    | cons k ks =>
      simp only [split, List.length_append, List.length_cons] at bound
      omega
  let X := insert a ({p} ∪ path.toFinset)
  have hn : X.Nonempty := Finset.insert_nonempty _ _
  have hX : X ⊆ supp G := walk.support
  have portB : OuterAt G X b := ⟨by simp [X, pb.ac.symm, (o.ne_of_nb pb.nb₃).symm, b_out],
    ⟨p, by simp [X], pb.nb₃.symm⟩⟩
  have portW : OuterAt G X w := ⟨by simp [X, (o.ne_of_nb aw.nb₃).symm, aw.ac.symm, w_out],
    ⟨a, by simp [X], aw.nb₃.symm⟩⟩
  have bw : b ≠ w := by
    rintro rfl
    exact girth.three _ _ _ walk.start aw.nb₃ pb.nb₃
  have apart : ¬ Nb G b w :=
    girth.four w a p b aw.ac.symm pb.ac aw.nb₃.symm walk.start.symm pb.nb₃
  have fit : ∃ f, QMap (del G X) f ∧ incident (dir G a w) (f b) (f w) := by
    cases dir G a w with
    | false =>
      obtain ⟨f, hf, ar⟩ := failure.one_arc theoremS ends girth hn hX portW portB bw.symm
        (fun ar => apart (Or.inl ar))
      exact ⟨f, hf, incident_false.2 ar⟩
    | true =>
      obtain ⟨f, hf, ar⟩ := failure.one_arc theoremS ends girth hn hX portB portW bw
        (fun ar => apart (Or.inr ar))
      exact ⟨f, hf, incident_true.2 ar⟩
  obtain ⟨f, hf, good⟩ := fit
  exact maps_of_pinned_blocking_path o cubic pure pb.nb₃ aw pb.ac a_out b_out
    (by simp [head]) walk.back hf (fun _ => good)

/-- Section 10.1 in simple-path form. This includes the pure blocking cycle
of Theorem 8.1 by forgetting the blocking property of its first two arcs. -/
theorem CoreFailure.no_pure_return {n : ℕ} (failure : CoreFailure n G)
    (theoremS : Stmt.ObstructionTheorem) (ends : ShortAfterErase) (girth : Girth5 G)
    (pure : Pure G p) : ¬ BlockingReturn G p a path := by
  classical
  intro initial
  let sizes (k : ℕ) := ∃ (a' : ℕ) (path' : List ℕ), path'.length = k ∧ BlockingReturn G p a' path'
  have existsSize : ∃ k, sizes k := ⟨path.length, a, path, rfl, initial⟩
  obtain ⟨a', path', size, best⟩ := Nat.find_spec existsSize
  apply failure.bad (smallest_return_maps failure theoremS ends girth pure best ?_)
  intro a'' path'' cycle
  rw [size]
  exact Nat.find_min' existsSize ⟨a'', path'', rfl, cycle⟩

/-- Theorem 8.1. A simple blocking cycle with at least three vertices cannot
pass through a pure vertex. -/
theorem CoreFailure.no_pure_blocking_cycle {n x : ℕ} {rest : List ℕ} (failure : CoreFailure n G)
    (theoremS : Stmt.ObstructionTheorem) (ends : ShortAfterErase) (girth : Girth5 G)
    (pure : Pure G p) (nodes : (p :: a :: x :: rest).Nodup) :
    ¬ (p :: a :: x :: (rest ++ [p])).IsChain (Blocks G) := by
  intro cycle
  obtain ⟨pa, afterP⟩ := List.isChain_cons_cons.1 cycle
  obtain ⟨ax, back⟩ := List.isChain_cons_cons.1 afterP
  exact failure.no_pure_return theoremS ends girth pure
    ⟨nodes, pa.nb, ⟨x, rest, rfl, ax.nb⟩, back⟩

/-- A reachable vertex can be reached by a list with no repeated vertex. -/
theorem simple_chain_of_reachable {V : Type*} {R : V → V → Prop} {u v : V}
    (reach : Relation.ReflTransGen R u v) :
    ∃ l : List V, l.Nodup ∧ l.IsChain R ∧ l.head? = some u ∧ l.getLast? = some v := by
  classical
  induction reach using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨[v], by simp, .singleton _, rfl, rfl⟩
  | @head x y step _ ih =>
    obtain ⟨l, distinct, chain, start, finish⟩ := ih
    by_cases hx : x ∈ l
    · obtain ⟨pre, tail, split⟩ := List.mem_iff_append.1 hx
      rw [split] at distinct chain finish
      exact ⟨x :: tail, distinct.of_append_right, chain.right_of_append, rfl,
        by rwa [List.getLast?_append_of_ne_nil pre (List.cons_ne_nil x tail)] at finish⟩
    · cases l with
      | nil => simp at start
      | cons z rest =>
        have zy : z = y := Option.some.inj start
        exact ⟨x :: z :: rest, List.nodup_cons.2 ⟨hx, distinct⟩,
          List.isChain_cons_cons.2 ⟨zy ▸ step, chain⟩, rfl, by simpa using finish⟩

/-- Lemma 10.1 in reachability form. No directed blocking walk can go from
the second neighbour `x` back to the pure vertex `p` while avoiding `a`. -/
theorem CoreFailure.no_blocking_walk_avoiding {n x : ℕ} (failure : CoreFailure n G)
    (theoremS : Stmt.ObstructionTheorem) (ends : ShortAfterErase) (girth : Girth5 G)
    (pure : Pure G p) (pa : Nb G p a) (ax : Nb G a x) (xp : x ≠ p) :
    ¬ Relation.ReflTransGen (fun u v => u ≠ a ∧ v ≠ a ∧ Blocks G u v) x p := by
  intro reach
  obtain ⟨l, distinct, chain, start, finish⟩ := simple_chain_of_reachable reach
  rcases List.eq_nil_or_concat' l with empty | ⟨front, last, ending⟩
  · simp [empty] at start
  · have last_p : last = p := by simpa [ending] using finish
    subst last
    cases front with
    | nil =>
      exact xp (by simpa [ending] using start.symm)
    | cons first tail =>
      have first_x : first = x := by simpa [ending] using start
      subst first
      rw [ending] at distinct chain
      have nd : (p :: x :: tail).Nodup :=
        (List.nodup_append_comm (l₁ := x :: tail) (l₂ := [p])).1 distinct
      obtain ⟨p_out, nd⟩ := List.nodup_cons.1 nd
      have p_a := failure.graph.oriented.ne_of_nb pa
      have avoids := List.IsChain.backwards_concat_induction (fun v => v ≠ a)
        (x :: tail) chain (fun {_ _} ar _ => ar.1) p_a
      have nodes : (p :: a :: x :: tail).Nodup :=
        List.nodup_cons.2 ⟨fun h => (List.mem_cons.1 h).elim p_a p_out,
          List.nodup_cons.2 ⟨fun h => avoids a h rfl, nd⟩⟩
      exact failure.no_pure_return theoremS ends girth pure
        ⟨nodes, pa, ⟨x, tail, rfl, ax⟩, chain.imp (fun _ _ ar => ar.2.2)⟩

end Seven
