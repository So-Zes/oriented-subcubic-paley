module

public import Draft.Core.RunIncidences

@[expose] public section

/-!
# The two predecessor pins of a good run

Both reductions delete the same cycle. The first pins the left site and
works unconditionally. The second pins the first interior site, restores
the pure left site before the arms, and ends at the third site.
-/

namespace Seven

open RunTable RunColour

variable {G : Finset (ℕ × ℕ)} {K : Finset ℕ} {u a b v : ℕ} {H : RunHead}

def RunHead.firstPlan (H : RunHead) (u a : ℕ) : PinPlan :=
  ⟨u,H.p,H.t₁,a,H.t₀,[],(H.d :: H.tail).reverse⟩

def RunHead.secondPlan (H : RunHead) (u t : ℕ) : PinPlan :=
  ⟨H.p,H.d,t,u,H.t₁,[u],H.tail.reverse⟩

theorem RunHead.first_deletion (H : RunHead) (u a b : ℕ) :
    (H.firstPlan u a).deleted a b = runCycle a b (H.nodes u) := by
  ext z
  simp [firstPlan, PinPlan.deleted, remaining, runCycle, nodes]
  tauto

theorem RunHead.second_deletion (H : RunHead) (u a b t : ℕ) :
    (H.secondPlan u t).deleted a b = runCycle a b (H.nodes u) := by
  ext z
  simp [secondPlan, PinPlan.deleted, remaining, runCycle, nodes]
  tauto

private theorem back_order {z : ℕ} {rest : List ℕ}
    (chain : (z :: rest).IsChain (Within K (fun i j => Blocks G i j ∧ Blocks G j i))) :
    BlockingOrder G {z} rest.reverse := by
  apply blockingOrder_of_chain
  have backwards : (z :: rest).IsChain (fun i j => Blocks G j i) := chain.imp (fun _ _ e => e.2.2.2)
  simpa only [List.reverse_cons] using (List.isChain_reverse.2 backwards)

theorem RunHead.Valid.first_plan (data : H.Valid G K u a b v) (o : Oriented G)
    (cubic : ∀ z ∈ supp G, deg G z = 3) : (H.firstPlan u a).Valid G a b v H.q H.r := by
  have pu := data.route.pure_middle o cubic (H.first_triple u)
  have chain := (List.isChain_cons.1 data.route.chain).2
  have ui := data.run.leftIn
  have pi := data.route.inside H.p (by simp [RunHead.nodes])
  have af := data.run.leftOut
  have bf := data.run.rightOut
  have distinct := data.route.distinct
  refine ⟨pu, data.site₀, data.site₁.nb₃, ?_, ?_, trivial, back_order chain, ?_, ?_, ?_⟩
  · simp [firstPlan, remaining]
  · have vm := data.final_mem
    simp [firstPlan] at vm ⊢
    tauto
  · simp only [firstPlan, remaining, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
      List.mem_toFinset, List.mem_reverse, List.mem_cons, List.not_mem_nil, or_false, not_or]
    simp only [RunHead.nodes, List.nodup_cons, List.mem_cons, not_or] at distinct
    grind
  · exact ⟨fun e => af (e ▸ pi), fun e => bf (e ▸ pi)⟩
  · intro z hz
    rw [H.first_deletion]
    apply data.outside
    simp only [firstPlan, List.mem_cons, List.not_mem_nil, or_false] at hz ⊢
    tauto

theorem RunHead.Valid.second_plan (data : H.Valid G K u a b v) (pu : Pure G u) (pd : Pure G H.d)
    {t : ℕ} (dt : Nb G H.d t) (outside : t ∉ runCycle a b (H.nodes u)) :
    (H.secondPlan u t).Valid G a b v H.q H.r := by
  have steps := (List.isChain_cons.1 (List.isChain_cons.1 data.route.chain).2).2
  have pIn := data.route.inside H.p (by simp [RunHead.nodes])
  have dIn := data.route.inside H.d (by simp [RunHead.nodes])
  have ui := data.run.leftIn
  have af := data.run.leftOut
  have bf := data.run.rightOut
  have distinct := data.route.distinct
  refine ⟨pd, data.site₁.swap₁, dt, ?_, ?_, ?_, back_order steps, ?_, ?_, ?_⟩
  · simp [secondPlan, remaining]
  · have vin := data.final_mem
    simpa [secondPlan] using vin
  · exact ⟨⟨a, by simp [secondPlan], pu.blocks data.run.left.symm⟩, trivial⟩
  · simp only [secondPlan, remaining, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
      List.mem_toFinset, List.mem_reverse, List.mem_cons, List.not_mem_nil, or_false, not_or]
    simp only [RunHead.nodes, List.nodup_cons, List.mem_cons, not_or] at distinct
    grind
  · exact ⟨fun e => af (e ▸ dIn), fun e => bf (e ▸ dIn)⟩
  · intro z hz
    rw [H.second_deletion]
    simp only [secondPlan, List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · exact data.outside _ (by simp)
    · exact data.outside _ (by simp)
    · exact outside
    · exact data.outside _ (by simp)

/-- Case (a): the two exceptions for a good run with pure first and third
sites would request intersecting pairs with distinct remote ends. -/
theorem RunHead.Valid.no_pure_pair {n : ℕ} (data : H.Valid G K u a b v) (failure : CoreFailure n G)
    (theoremS : Stmt.ObstructionTheorem) (ends : ShortAfterErase) (girth : Girth5 G) (sep : NoSharedPentagon G)
    (good : (u,a) ∈ G) (pu : Pure G u) (pd : Pure G H.d) {t : ℕ}
    (dt : Nb G H.d t) (outside : t ∉ runCycle a b (H.nodes u)) : False := by
  have F := data.first_plan failure.graph.oriented failure.graph.cubic
  have S := data.second_plan pu pd dt outside
  have B := F.beta failure theoremS ends girth sep data.arm₁ data.arm₂ good data.entry data.run.middle data.exit
    (data.first_request girth _)
  have C := S.beta failure theoremS ends girth sep data.arm₁ data.arm₂ good data.entry data.run.middle data.exit
    (data.second_request failure.graph.oriented girth sep dt _)
  obtain ⟨h, D⟩ := F.detours failure.graph.oriented data.entry data.run.middle data.exit
  obtain ⟨k, E⟩ := S.detours failure.graph.oriented data.entry data.run.middle data.exit
  rw [H.first_deletion] at D B
  rw [H.second_deletion] at E C
  have old : (H.firstPlan u a).request G = (H.t₀,H.t₁) ∨ (H.firstPlan u a).request G = (H.t₁,H.t₀) := by
    unfold PinPlan.request directed
    split <;> simp [RunHead.firstPlan]
  have next : (H.secondPlan u t).request G = (H.t₁,t) ∨ (H.secondPlan u t).request G = (t,H.t₁) := by
    unfold PinPlan.request directed
    split <;> simp [RunHead.secondPlan]
  obtain ⟨touch, ne⟩ := consecutive_requests (data.remote_distinct girth dt outside) old next
  exact D.incompatible E failure.graph.oriented failure.subcubic girth touch ne B C

end Seven
