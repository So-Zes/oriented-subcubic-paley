module

public import Draft.Lemmas.L20j_SplicePatch

@[expose] public section

namespace Seven

/-- The three outside endpoints lost an incidence. Counts in their remainder
change by fixed amounts on inserting x or the pair r,x. -/
theorem patch_counts {V : Type*} [DecidableEq V] {G : SparseInstance V} (P : SplicePatch G) :
    (∀ v ∈ [P.a,P.b,P.y], arcDegree P.base.arcs v ≤ 2) ∧
    ∀ s ⊆ P.base.vertices, cutDeficit G.arcs s = cutDeficit P.base.arcs s ∧
      (P.a ∈ s → P.b ∈ s → cutDeficit G.arcs (insert P.x s) = cutDeficit P.base.arcs s - 1) ∧
      (P.a ∈ s → P.b ∈ s → P.y ∈ s →
        cutDeficit G.arcs (insert P.r (insert P.x s)) = cutDeficit P.base.arcs s - 2) := by
  have xp : P.r ≠ P.x := fun h => P.freshR (Finset.mem_insert.mpr (Or.inl h))
  have rp : P.r ∉ P.base.vertices := fun h => P.freshR (Finset.mem_insert_of_mem h)
  have dcons (es : List (V × V)) (v u w : V) (b : Bool) :
      arcDegree (vertexArc u (b,w) :: es) v =
        arcDegree es v + (if u = v then 1 else 0) + (if w = v then 1 else 0) := by
    cases b <;> by_cases h : u = v <;> by_cases k : w = v <;>
      simp [vertexArc,arcDegree,h,k] <;> omega
  have icons (es : List (V × V)) (t : Finset V) (u w : V) (b : Bool) :
      insideCount (vertexArc u (b,w) :: es) t =
        insideCount es t + (if u ∈ t ∧ w ∈ t then 1 else 0) := by
    cases b <;> by_cases h : u ∈ t <;> by_cases k : w ∈ t <;> simp [vertexArc,insideCount,h,k]
  constructor
  · intro v hv
    have dg := G.degree_le v
    have dl : arcDegree G.arcs v = arcDegree
        (vertexArc P.r (P.rx,P.x) :: vertexArc P.r (P.ry,P.y) ::
          vertexArc P.x (P.xa,P.a) :: vertexArc P.x (P.xb,P.b) :: P.base.arcs) v := congrArg₂ (· + ·)
      (P.permutation.countP_eq (fun e => decide (e.1 = v)))
      (P.permutation.countP_eq (fun e => decide (e.2 = v)))
    rw [dl,dcons,dcons,dcons,dcons] at dg
    simp at hv
    rcases hv with rfl | rfl | rfl <;> simp only [ite_true,eq_self] at dg <;> omega
  · intro s hs
    have rs : P.r ∉ s := fun h => rp (hs h)
    have xs : P.x ∉ s := fun h => P.freshX (hs h)
    have expanded (t : Finset V) : insideCount G.arcs t =
        insideCount P.base.arcs t +
        (if P.x ∈ t ∧ P.b ∈ t then 1 else 0) +
        (if P.x ∈ t ∧ P.a ∈ t then 1 else 0) +
        (if P.r ∈ t ∧ P.y ∈ t then 1 else 0) +
        (if P.r ∈ t ∧ P.x ∈ t then 1 else 0) := by
      unfold insideCount
      rw [P.permutation.countP_eq _]
      change insideCount _ t = _
      rw [icons,icons,icons,icons]
      rfl
    have same (t : Finset V) (h : ∀ v ∈ P.base.vertices, v ∈ t ↔ v ∈ s) :
        insideCount P.base.arcs t = insideCount P.base.arcs s := by
      apply List.countP_congr
      intro e he
      obtain ⟨ha,hb⟩ := P.base.ends e he
      simp only [h e.1 ha, h e.2 hb]
    have nx (v : V) (hv : v ∈ P.base.vertices) : v ≠ P.x := fun e => P.freshX (e ▸ hv)
    have nr (v : V) (hv : v ∈ P.base.vertices) : v ≠ P.r := fun e => rp (e ▸ hv)
    have ix := same (insert P.x s) fun v hv => by simp [nx v hv]
    have ir := same (insert P.r (insert P.x s)) fun v hv => by simp [nx v hv,nr v hv]
    constructor
    · simp [cutDeficit,expanded s,rs,xs]
    constructor
    · intro ha hb
      simp [cutDeficit,expanded,ix,rs,xs,xp,ha,hb]
      omega
    · intro ha hb hy
      simp [cutDeficit,expanded,ir,rs,xs,xp,ha,hb,hy]
      omega

end Seven
