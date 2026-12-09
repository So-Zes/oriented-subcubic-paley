module

public import Draft.Core.ClosedComponent
public import Draft.Core.FunctionalComponent

@[expose] public section

/-!
# The clean-cycle and closed-tree alternatives

At each mixed vertex the unique blocked neighbour lies on the minority arc.
Along a blocking cycle of length at least three these minority arcs have a
common sense. They are exactly the internal arcs in that sense. The third
neighbour at each site is exterior and is smooth there.
-/

namespace Seven

variable {G : Finset (ℕ × ℕ)} {K : Finset ℕ}

/-- An induced directed cycle in either sense, with all exterior neighbours
smooth at their sites and all spokes of the opposite sense. -/
structure CleanBlockingCycle (G : Finset (ℕ × ℕ)) (K : Finset ℕ)
    (s : Bool) (root : ℕ) (tail : List ℕ) : Prop where
  source : SourceComponent (Blocks G) K
  trace : CycleTrace (Blocks G) K root tail
  length : 5 ≤ (root :: tail).length
  directed : ((root :: tail) ++ [root]).IsChain (SArc G s)
  induced : ∀ u ∈ K, ∀ v ∈ K, Nb G u v ↔
    [u, v] <:+: ((root :: tail) ++ [root]) ∨ [v, u] <:+: ((root :: tail) ++ [root])
  exterior : ∀ u ∈ K, ∀ v ∉ K, Nb G u v → SArc G (!s) u v ∧ ¬ Blocks G v u

/-- The two non-minority incidences have the opposite sign to the blocked arc. -/
theorem Blocks.other_sign {u v w : ℕ} {s : Bool} (mixed : ¬ Pure G u)
    (b : Blocks G u v) (ar : SArc G s u v) (ne : w ≠ v) (n : Nb G u w) : SArc G (!s) u w := by
  obtain ⟨t, others⟩ := (blocks_iff.1 b).2
  have diff : t ≠ s := by
    rintro rfl
    apply mixed (pure_iff.2 ⟨t, fun z nb => ?_⟩)
    by_cases eq : z = v
    · exact eq ▸ ar
    · exact others z eq nb
  rw [← Bool.eq_not_of_ne diff]
  exact others w ne n

private theorem trace_length_five {root : ℕ} {tail : List ℕ}
    (trace : CycleTrace (Blocks G) K root tail) (large : 3 ≤ K.card) (girth : Girth5 G) :
    5 ≤ (root :: tail).length := by
  have three : 3 ≤ (root :: tail).length := trace.length ▸ large
  have cycle := trace.chain.imp (fun _ _ ar => ar.2.2.nb)
  cases tail with
  | nil => simp at three
  | cons a t =>
    cases t with
    | nil => simp at three
    | cons b t =>
      obtain ⟨ra, afterR⟩ := List.isChain_cons_cons.1 cycle
      obtain ⟨ab, afterA⟩ := List.isChain_cons_cons.1 afterR
      cases t with
      | nil => exact False.elim (girth.three root a b ra ab (List.isChain_cons_cons.1 afterA).1.symm)
      | cons c t =>
        cases t with
        | nil =>
          have r_b : root ≠ b := fun e => (List.nodup_cons.1 trace.distinct).1 (by simp [e])
          have a_c : a ≠ c := fun e =>
            (List.nodup_cons.1 (List.nodup_cons.1 trace.distinct).2).1 (by simp [e])
          obtain ⟨bc, afterB⟩ := List.isChain_cons_cons.1 afterA
          exact False.elim (girth.four root a b c r_b a_c ra ab bc (List.isChain_cons_cons.1 afterB).1)
        | cons d t => simp

/-- A large source component consisting of mixed vertices is a clean cycle. -/
theorem clean_cycle_of_mixed (o : Oriented G) (cubic : ∀ v ∈ supp G, deg G v = 3)
    (girth : Girth5 G) (comp : SourceComponent (Blocks G) K) (large : 3 ≤ K.card)
    (mixed : ∀ i ∈ K, ¬ Pure G i) : ∃ s root tail, CleanBlockingCycle G K s root tail := by
  obtain ⟨p, hp⟩ := comp.nonempty
  have two : 1 < K.card := by omega
  have unique (u : ℕ) (hu : u ∈ K) (v w : ℕ) (uv : Blocks G u v) (uw : Blocks G u w) : v = w :=
    blocks_unique o (cubic u uv.nb.left_mem) (mixed u hu) uv uw
  obtain ⟨tail, trace⟩ := comp.functional_trace two (fun _ b => o.not_nb_self b.nb) unique hp
  obtain ⟨q, _, pq⟩ := comp.outgoing two hp
  let s := dir G p q
  let good (u : ℕ) := ∀ v, Blocks G u v → SArc G s u v
  have first : good p := fun v pv => unique p hp v q pv pq ▸ sarc_dir pq.nb
  have propagate {u v : ℕ} (step : Within K (Blocks G) u v) (h : good u) : good v := by
    intro w vw
    have ne : u ≠ w := by
      rintro rfl
      have le := comp.card_le_two_of_mutual step.1 step.2.2 vw (unique u step.1) (unique v step.2.1)
      omega
    have ar := sarc_dir vw.nb
    have side := vw.other_sign (mixed v step.2.1) ar ne step.2.2.nb.symm
    have eq := Bool.not_inj (side.unique o (h v step.2.2).symm)
    exact eq ▸ ar
  have all := comp.propagate hp good first (fun {_ _} => propagate)
  have block_of_sign {u v : ℕ} (hu : u ∈ K) (uv : SArc G s u v) : Blocks G u v := by
    obtain ⟨w, _, b⟩ := comp.outgoing two hu
    by_cases ne : v = w
    · exact ne ▸ b
    · have opp := b.other_sign (mixed u hu) (all u hu w b) ne uv.nb
      exact False.elim ((Bool.eq_not_self s).1 (uv.unique o opp))
  refine ⟨s, p, tail, comp, trace, trace_length_five trace large girth, ?_, ?_, ?_⟩
  · exact trace.chain.imp (fun u v ar => all u ar.1 v ar.2.2)
  · intro u hu v hv
    constructor
    · intro edge
      obtain ⟨t, ar⟩ := nb_iff_sarc.1 edge
      by_cases ts : t = s
      · exact Or.inl ((trace.arc_iff unique hu).1 (block_of_sign hu (ts ▸ ar)))
      · have reversed : SArc G s v u := by simpa [Bool.eq_not_of_ne ts] using ar.symm
        exact Or.inr ((trace.arc_iff unique hv).1 (block_of_sign hv reversed))
    · rintro (forward | backward)
      · exact ((trace.arc_iff unique hu).2 forward).nb
      · exact ((trace.arc_iff unique hv).2 backward).nb.symm
  · intro u hu w hw n
    obtain ⟨v, hv, b⟩ := comp.outgoing two hu
    exact ⟨b.other_sign (mixed u hu) (all u hu v b) (fun e => hw (e ▸ hv)) n,
      fun blocks => hw (comp.closed blocks hu)⟩

/-- Theorem 8.2. An exact-order failure has a source component that is either
a closed tree or a clean directed cycle of length at least five. -/
theorem CoreFailure.blocking_dichotomy {n : ℕ} (failure : CoreFailure n G)
    (theoremS : Stmt.ObstructionTheorem) (ends : ShortAfterErase) (girth : Girth5 G) :
    ∃ K ⊆ supp G, ClosedBlockingTree G K ∨ ∃ s root tail, CleanBlockingCycle G K s root tail := by
  classical
  obtain ⟨K, sub, component⟩ := failure.source_component
  refine ⟨K, sub, ?_⟩
  by_cases small : K.card ≤ 2
  · exact Or.inl (failure.closed_tree_of_small theoremS ends girth component small)
  by_cases pure : ∃ p ∈ K, Pure G p
  · obtain ⟨p, hp, pure⟩ := pure
    exact Or.inl (failure.closed_tree_of_pure theoremS ends girth component hp pure)
  · exact Or.inr (clean_cycle_of_mixed failure.graph.oriented failure.graph.cubic girth component
      (by omega) (fun p hp h => pure ⟨p, hp, h⟩))

end Seven
