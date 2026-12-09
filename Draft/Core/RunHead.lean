module

public import Draft.Core.RunRoute

@[expose] public section

/-!
# The first three sites of a run route

Name its first proper interior site and the following site, which may be
the final leaf. The two exterior ports at these first sites and both ends
of the arm pair are retained in the common shore of the two reductions.
-/

namespace Seven

structure RunHead where
  p : ℕ
  d : ℕ
  tail : List ℕ
  t₀ : ℕ
  t₁ : ℕ
  q : ℕ
  r : ℕ

def RunHead.nodes (H : RunHead) (u : ℕ) := u :: H.p :: H.d :: H.tail

structure RunHead.Valid (H : RunHead) (G : Finset (ℕ × ℕ)) (K : Finset ℕ) (u a b v : ℕ) : Prop where
  run : ArmRun G K u a b v
  route : TreeRoute G K (H.nodes u)
  last : (H.d :: H.tail).getLast? = some v
  arm₁ : Star G a u b H.q
  arm₂ : Star G b v a H.r
  entry : (H.q,a) ∈ G
  exit : (b,H.r) ∈ G
  site₀ : Star G u H.p a H.t₀
  site₁ : Star G H.p u H.d H.t₁
  outside : ∀ z ∈ [H.q,H.r,H.t₀,H.t₁], z ∉ runCycle a b (H.nodes u)

variable {G : Finset (ℕ × ℕ)} {K : Finset ℕ} {u a b v n : ℕ} {H : RunHead}

theorem RunHead.Valid.final_mem (data : H.Valid G K u a b v) : v ∈ H.d :: H.tail := by
  obtain ⟨front, form⟩ := List.getLast?_eq_some_iff.1 data.last
  simp [form]

theorem RunHead.first_triple (H : RunHead) (u : ℕ) : [u,H.p,H.d] <:+: H.nodes u :=
  ⟨[], H.tail, rfl⟩

/-- All data for the first request exist for every adjacent pair of arms. -/
theorem ArmRun.head (run : ArmRun G K u a b v) (failure : CoreFailure n G)
    (theoremS : Stmt.ObstructionTheorem) (ends : ShortAfterErase) (girth : Girth5 G)
    (tree : ClosedBlockingTree G K) : ∃ H : RunHead, H.Valid G K u a b v := by
  have o := failure.graph.oriented
  have cubic := failure.graph.cubic
  obtain ⟨p, mid, route⟩ := run.tree_route failure theoremS ends girth tree
  obtain ⟨q,r,first,second,qa,br,_,_⟩ := run.ends o cubic tree girth
  cases eq : mid ++ [v] with
  | nil => simp at eq
  | cons d tail =>
    have pattern : TreeRoute G K (u :: p :: d :: tail) := by rwa [eq] at route
    have last : (d :: tail).getLast? = some v := by rw [← eq]; simp
    have vm : v ∈ d :: tail := by rw [← eq]; simp
    have triple : [u,p,d] <:+: (u :: p :: d :: tail) := ⟨[],tail,rfl⟩
    have steps := List.isChain_cons_cons.1 (pattern.chain.infix triple)
    have up := steps.1.2.2.1.nb
    have pd := (List.isChain_cons_cons.1 steps.2).1.2.2.1.nb
    have pin := steps.1.2.1
    have ud : u ≠ d := fun e => (List.nodup_cons.1 pattern.distinct).1 (by simp [e])
    have pu := (o.ne_of_nb up).symm
    have pv : p ≠ v := fun e => (List.nodup_cons.1 (List.nodup_cons.1 pattern.distinct).2).1 (e.symm ▸ vm)
    obtain ⟨t₀, st₀⟩ := exists_star₂ o (cubic u up.left_mem) up run.left.symm
      (fun e => run.leftOut (e ▸ pin))
    obtain ⟨t₁, st₁⟩ := exists_star₂ o (cubic p up.right_mem) up.symm pd ud
    have original : TreeRoute G K (u :: ((p :: mid) ++ [v])) := route
    obtain ⟨Fq, Fr⟩ := run.exit_ports failure theoremS ends girth tree original first second
    have chain : [u,p,d] <:+: u :: ((p :: mid) ++ [v]) := by
      simpa only [List.cons_append, eq] using triple
    have Ft₁ := run.middle_port failure theoremS ends girth tree original chain pu pv st₁
    have Ft₀ := run.first_port girth pattern st₀.swap₁
    let H : RunHead := ⟨p,d,tail,t₀,t₁,q,r⟩
    refine ⟨H, run, pattern, last, first, second, qa, br, st₀, st₁, ?_⟩
    intro w hw
    change w ∈ [q,r,t₀,t₁] at hw
    change w ∉ runCycle a b (u :: p :: d :: tail)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl
    · simpa only [List.cons_append, eq] using Fq
    · simpa only [List.cons_append, eq] using Fr
    · exact Ft₀
    · simpa only [List.cons_append, eq] using Ft₁

end Seven
