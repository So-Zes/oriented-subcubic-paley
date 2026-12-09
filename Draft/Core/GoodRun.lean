module

public import Draft.Core.RunMixed
public import Draft.Core.RunPentagon
public import Draft.Core.TreeReversal

@[expose] public section

/-!
# No good-oriented run

At a pure left site the next interior vertex is pure. If the third site
is pure too, the two pin plans conflict. A mixed third site ends a
pentagon forbidden by the through-vertex lemma. A mixed left site gives
the ten-vertex patch. Reversal exchanges the choices of the good end.
-/

namespace Seven

variable {G : Finset (ℕ × ℕ)} {K : Finset ℕ} {u a b v n : ℕ} {H : RunHead}

private theorem front_of_mixed (data : H.Valid G K u a b v) (o : Oriented G)
    (cubic : ∀ z ∈ supp G, deg G z = 3) (mixed : ¬ Pure G H.d) :
    H.d = v ∧ H.nodes u = [u,H.p,v] := by
  cases eq : H.tail with
  | nil =>
    have dv : H.d = v := by simpa [eq] using data.last
    exact ⟨dv, by simp [RunHead.nodes, eq, dv]⟩
  | cons j js =>
    have triple : [H.p,H.d,j] <:+: H.nodes u := ⟨[u],js,by simp [RunHead.nodes, eq]⟩
    exact False.elim (mixed (data.route.pure_middle o cubic triple))

/-- The third site always has a neighbour outside the cycle, whether it is
internal or is itself the right site. -/
private theorem third_site_port (data : H.Valid G K u a b v) (failure : CoreFailure n G)
    (theoremS : Stmt.ObstructionTheorem) (ends : ShortAfterErase) (girth : Girth5 G)
    (tree : ClosedBlockingTree G K) : ∃ t, Nb G H.d t ∧ t ∉ runCycle a b (H.nodes u) := by
  have o := failure.graph.oriented
  have cub := failure.graph.cubic
  have pd := data.site₁.nb₂
  have pin := data.route.inside H.p (by simp [RunHead.nodes])
  cases tail : H.tail with
  | nil =>
    have dv : H.d = v := by simpa [tail] using data.last
    have db := dv.symm ▸ data.run.right.symm
    obtain ⟨t, star⟩ := exists_star₂ o (cub H.d pd.right_mem) pd.symm db (fun eq => data.run.rightOut (eq ▸ pin))
    refine ⟨t, star.nb₃, ?_⟩
    have da : ¬ Nb G H.d a := fun na => girth.three H.d b a db (Nb.of_mem' data.run.middle) na
    have du : ¬ Nb G H.d u := fun nu => data.run.separated_sites girth (dv ▸ nu.symm)
    simp only [runCycle, RunHead.nodes, tail, Finset.mem_insert, List.mem_toFinset, List.mem_cons,
      List.not_mem_nil, or_false, not_or]
    exact ⟨fun eq => da (eq ▸ star.nb₃), star.bc.symm, fun eq => du (eq ▸ star.nb₃),
      star.ac.symm, (o.ne_of_nb star.nb₃).symm⟩
  | cons k ks =>
    have triple : [H.p,H.d,k] <:+: H.nodes u := ⟨[u],ks,by simp [RunHead.nodes, tail]⟩
    have nd := data.route.distinct.sublist triple.sublist
    have pk : H.p ≠ k := fun e => (List.nodup_cons.1 nd).1 (by simp [e])
    have dk := (List.isChain_cons_cons.1 (List.isChain_cons_cons.1 (data.route.chain.infix triple)).2).1.2.2.1.nb
    obtain ⟨t, star⟩ := exists_star₂ o (cub H.d pd.right_mem) pd.symm dk pk
    obtain ⟨m, form⟩ := List.getLast?_eq_some_iff.1 data.last
    have canonical : H.nodes u = u :: ((H.p :: m) ++ [v]) := by simp only [RunHead.nodes, List.cons_append, ← form]
    have du : H.d ≠ u := fun e => (List.nodup_cons.1 data.route.distinct).1 (by simp [e])
    have last : (k :: ks).getLast? = some v := by simpa [tail] using data.last
    obtain ⟨more, lastEq⟩ := List.getLast?_eq_some_iff.1 last
    have vin : v ∈ H.tail := by rw [tail, lastEq]; simp
    have dv : H.d ≠ v := fun e => (List.nodup_cons.1 (List.nodup_cons.1 (List.nodup_cons.1
      data.route.distinct).2).2).1 (e.symm ▸ vin)
    refine ⟨t, star.nb₃, ?_⟩
    rw [canonical]
    exact data.run.middle_port failure theoremS ends girth tree (canonical ▸ data.route) (canonical ▸ triple) du dv star

/-- The first incidence at a run cannot point into its first arm. -/
theorem CoreFailure.no_good_left (failure : CoreFailure n G) (theoremS : Stmt.ObstructionTheorem)
    (ends : ShortAfterErase) (girth : Girth5 G) (sep : NoSharedPentagon G) (pent : PentagonBlocks G)
    (tree : ClosedBlockingTree G K) (run : ArmRun G K u a b v) : (u,a) ∉ G := by
  intro good
  obtain ⟨H, data⟩ := run.head failure theoremS ends girth tree
  by_cases pure : Pure G u
  · by_cases third : Pure G H.d
    · obtain ⟨t, dt, out⟩ := third_site_port data failure theoremS ends girth tree
      exact data.no_pure_pair failure theoremS ends girth sep good pure third dt out
    · obtain ⟨dv, shape⟩ := front_of_mixed data failure.graph.oriented failure.graph.cubic third
      exact run.no_terminal_mixed failure theoremS ends girth pent tree (shape ▸ data.route) good (dv ▸ third)
  · exact data.no_mixed_good failure theoremS ends girth sep good pure

/-- Lemma 10.3 in both orientations. -/
theorem CoreFailure.no_good_run (failure : CoreFailure n G) (theoremS : Stmt.ObstructionTheorem)
    (ends : ShortAfterErase) (girth : Girth5 G) (sep : NoSharedPentagon G) (pent : PentagonBlocks G)
    (tree : ClosedBlockingTree G K) : NoGoodRun G K := by
  intro u a b v run
  refine ⟨failure.no_good_left theoremS ends girth sep pent tree run, ?_⟩
  exact fun outgoing => failure.reversed.no_good_left theoremS ends (girth5_rev.2 girth) sep.reversed pent.reversed
    tree.reversed run.reversed (mem_rev'.2 outgoing)

end Seven
