module

public import Draft.Core.RunPlans
public import Draft.Core.MixedRunShore

@[expose] public section

/-!
# A good run beginning at a mixed site

The first exception has its square directed from (r,t₁) to (q,t₀).
Its two closing vertices supply the rest of the ten-vertex patch. The
third site and the right site may coincide; both are exterior to that patch.
-/

namespace Seven

open RunTable

private theorem signs_of_through {A : Finset (ℕ × ℕ)} {i z j : ℕ} (p : Through A i z j) :
    ∃ s, SArc A s i z ∧ SArc A s z j :=
  p.elim (fun f => ⟨true, sarc_true.2 f.1, sarc_true.2 f.2⟩)
    (fun f => ⟨false, sarc_false.2 f.2, sarc_false.2 f.1⟩)

variable {G : Finset (ℕ × ℕ)} {K : Finset ℕ} {u a b v n : ℕ} {H : RunHead}

/-- The minority tree incidence at the left site makes the next site a source. -/
private theorem mixed_signs (data : H.Valid G K u a b v) (failure : CoreFailure n G)
    (mixed : ¬ Pure G u) (good : (u,a) ∈ G) :
    (u,H.t₀) ∈ G ∧ (H.p,u) ∈ G ∧ (H.p,H.t₁) ∈ G ∧ (H.p,H.d) ∈ G := by
  have o := failure.graph.oriented
  have up := (List.isChain_cons_cons.1 data.route.chain).1.2.2.1
  obtain ⟨s, sa, st⟩ := data.site₀.blocks_iff.1 up
  obtain rfl : s = true := sa.unique o (sarc_true.2 good)
  have rev : (H.p,u) ∈ G := up.nb.resolve_left (fun other => mixed
    (data.site₀.pure_iff.2 ⟨true, sarc_true.2 other, sa, st⟩))
  have pure := data.route.pure_middle o failure.graph.cubic (H.first_triple u)
  obtain ⟨d, all⟩ := pure_iff.1 pure
  obtain rfl : d = true := (all u data.site₁.nb₁).unique o (sarc_true.2 rev)
  exact ⟨sarc_true.1 st, rev, sarc_true.1 (all _ data.site₁.nb₃),
    sarc_true.1 (all _ data.site₁.nb₂)⟩

/-- In case (b), the beta square is already incompatible with the core failure. -/
private theorem mixed_frame (data : H.Valid G K u a b v) (failure : CoreFailure n G) (girth : Girth5 G)
    (good : (u,a) ∈ G) (ut : (u,H.t₀) ∈ G) (pu : (H.p,u) ∈ G) (pt : (H.p,H.t₁) ∈ G) (pd : (H.p,H.d) ∈ G)
    (beta : BetaSquare (del G (runCycle a b (H.nodes u))) (H.r,H.q) (H.t₁,H.t₀)) : False := by
  let W := runCycle a b (H.nodes u)
  obtain ⟨z,w, distinct, rt, tq, rz, qw⟩ := beta
  obtain ⟨s, ra, zb⟩ := signs_of_through rz
  obtain ⟨t, qc, wd⟩ := signs_of_through qw
  let old := [H.r,H.q,H.t₁,H.t₀,z,w]
  let part := [a,b,u,H.p]
  let all := old ++ part
  let x := fun i : Fin 10 => all[i.val]'(by exact i.isLt)
  have old_out : ∀ j ∈ old, j ∉ W := by
    intro j hj
    simp only [old, List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl | rfl | rfl
    · exact data.outside _ (by simp)
    · exact data.outside _ (by simp)
    · exact data.outside _ (by simp)
    · exact data.outside _ (by simp)
    · exact (nb_del.1 rz.left).2.2
    · exact (nb_del.1 qw.left).2.2
  have part_in : ∀ j ∈ part, j ∈ W := by
    intro j hj
    simp only [part, List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl <;> simp [W, runCycle, RunHead.nodes]
  have nd := data.route.distinct
  have ui := data.run.leftIn
  have pi := data.route.inside H.p (by simp [RunHead.nodes])
  have di := data.route.inside H.d (by simp [RunHead.nodes])
  have vi := data.run.rightIn
  have ai := data.run.leftOut
  have bi := data.run.rightOut
  have ab := failure.graph.oriented.ne_of_nb (Nb.of_mem data.run.middle)
  have uv := data.run.different_sites girth
  have vm := data.final_mem
  have keys : part.Nodup ∧ H.d ∉ part ∧ v ∉ part := by
    simp only [RunHead.nodes, part, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at nd vm ⊢
    grind
  have named : all.Nodup := List.nodup_append'.2
    ⟨distinct, keys.1, fun {_} he hi => old_out _ he (part_in _ hi)⟩
  have inj : Function.Injective x := fun i j eq => Fin.ext (named.getElem_inj_iff.1 eq)
  have outside {j : ℕ} (hj : j ∈ W) (away : j ∉ part) : j ∉ range x := by
    intro bound
    obtain ⟨i, eq⟩ := mem_range.1 bound
    have used : j ∈ all := eq ▸ List.getElem_mem (l := all) (n := i.val) i.isLt
    exact (List.mem_append.1 used).elim (fun h => old_out _ h hj) away
  have vout : v ∉ range x := outside (by
    simp [W,runCycle,RunHead.nodes]
    exact Or.inr (Or.inr (Or.inr (Or.inr (List.mem_cons.1 vm))))) keys.2.2
  have dout : H.d ∉ range x := outside (by simp [W, runCycle, RunHead.nodes]) keys.2.1
  have frame : MixedRunPatch.Frame G x v H.d s t := by
    refine ⟨inj, vout, dout, ?_, data.run.right, pd⟩
    intro e he
    simp only [MixedRunPatch.innerEdges, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact sarc_true.2 (del_subset rt)
    · exact sarc_true.2 (del_subset tq)
    · exact sarc_true.2 data.run.middle
    · exact sarc_true.2 data.entry
    · exact sarc_true.2 data.exit
    · exact sarc_true.2 good
    · exact sarc_true.2 ut
    · exact sarc_true.2 pu
    · exact sarc_true.2 pt
    · exact ra.mono del_subset
    · exact zb.mono del_subset
    · exact qc.mono del_subset
    · exact wd.mono del_subset
  exact frame.excluded failure

theorem RunHead.Valid.no_mixed_good (data : H.Valid G K u a b v) (failure : CoreFailure n G)
    (theoremS : Stmt.ObstructionTheorem) (ends : ShortAfterErase) (girth : Girth5 G) (sep : NoSharedPentagon G)
    (good : (u,a) ∈ G) (mixed : ¬ Pure G u) : False := by
  obtain ⟨ut,pu,pt,pd⟩ := mixed_signs data failure mixed good
  have valid := data.first_plan failure.graph.oriented failure.graph.cubic
  have beta := valid.beta failure theoremS ends girth sep data.arm₁ data.arm₂ good data.entry
    data.run.middle data.exit (data.first_request girth _)
  rw [H.first_deletion] at beta
  have req : (H.firstPlan u a).request G = (H.t₁,H.t₀) := by
    simp [PinPlan.request, RunHead.firstPlan, directed, dir, ut]
  exact mixed_frame data failure girth good ut pu pt pd (req ▸ beta)

end Seven
