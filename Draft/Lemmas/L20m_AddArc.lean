module

public import Draft.Lemmas.L20j_SplicePatch

@[expose] public section

namespace Seven

/-- One new directed edge preserves sparsity when both endpoints have capacity
and every set containing the pair has deficit at least five. -/
theorem sparse_add_arc {V : Type*} [DecidableEq V] (H : SparseInstance V) (p q : V)
    (hp : p ∈ H.vertices) (hq : q ∈ H.vertices) (hne : p ≠ q)
    (dp : arcDegree H.arcs p ≤ 2) (dq : arcDegree H.arcs q ≤ 2) (slack : pairSlack H p q) :
    ∃ K : SparseInstance V, K.vertices = H.vertices ∧ K.arcs = (p,q) :: H.arcs := by
  refine ⟨⟨H.vertices, (p,q) :: H.arcs, ?_, ?_, ?_⟩, rfl, rfl⟩
  · intro e he
    rcases List.mem_cons.mp he with rfl | h
    · exact ⟨hp,hq⟩
    · exact H.ends e h
  · intro v
    obtain rfl | hn := eq_or_ne v p
    · simp [arcDegree, Ne.symm hne] at dp ⊢
      omega
    obtain rfl | hn' := eq_or_ne v q
    · simpa [arcDegree, hne, Nat.add_assoc] using Nat.succ_le_succ dq
    · simpa [arcDegree, Ne.symm hn, Ne.symm hn'] using H.degree_le v
  · intro s hs hsne
    have hb := H.sparse s hs hsne
    by_cases hp' : p ∈ s
    · by_cases hq' : q ∈ s
      · have hl := slack s hs hp' hq'
        simp [cutDeficit, insideCount, hp', hq'] at hl ⊢
        omega
      · simpa [cutDeficit,insideCount,hq'] using hb
    · simpa [cutDeficit,insideCount,hp'] using hb

end Seven
