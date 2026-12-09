module

public import Draft.Lemmas.L17_PaleySplice
public import Draft.Lemmas.L20k_FindPatch
public import Draft.Lemmas.L20m_AddArc
public import Draft.Lemmas.L20o_PatchPairs
public import Draft.Lemmas.L20p_TwoCentres

@[expose] public section

namespace Seven

/-- In the absence of a contractible tight set, remove a leaf or splice a degree-two
vertex together with a neighbour. The exceptional double crossing gives K₂,₃. -/
theorem sparse_primitive {V : Type*} [DecidableEq V] (G : SparseInstance V)
    (ih : G.SmallerMaps)
    (primitive : ∀ s : Finset V, s ⊂ G.vertices → cutDeficit G.arcs s = 3 → s.card ≤ 1) :
    G.Maps := by
  classical
  rcases find_splice_patch G ih with coloured | hasPatch
  · exact coloured
  obtain ⟨P⟩ := hasPatch
  obtain ⟨standard,cross⟩ := patch_pairs P primitive
  obtain ⟨deg,_⟩ := patch_counts P
  have sub : P.base.vertices ⊆ G.vertices := by
    rw [P.vertexSet]
    exact (Finset.subset_insert _ _).trans (Finset.subset_insert _ _)
  have ltBase : P.base.vertices ⊂ G.vertices :=
    (Finset.ssubset_iff_of_subset sub).mpr ⟨P.x,by rw [P.vertexSet]; simp,P.freshX⟩
  have directed {u v : V} (hu : u ∈ P.base.vertices) (hv : v ∈ P.base.vertices)
      (ne : u ≠ v) (du : arcDegree P.base.arcs u ≤ 2) (dv : arcDegree P.base.arcs v ≤ 2)
      (slack : pairSlack P.base u v) : ∃ f : V → Fin 7,
        (∀ e ∈ P.base.arcs, paley (f e.1) (f e.2)) ∧ paley (f u) (f v) := by
    obtain ⟨H,vh,eh⟩ := sparse_add_arc P.base u v hu hv ne du dv slack
    obtain ⟨f,hf⟩ := ih H (vh ▸ ltBase)
    rw [eh] at hf
    exact ⟨f,fun e he => hf _ (List.mem_cons_of_mem _ he),hf _ (List.mem_cons_self ..)⟩
  have pick {u v : V} (hu : u ∈ P.base.vertices) (hv : v ∈ P.base.vertices)
      (ne : u ≠ v) (du : arcDegree P.base.arcs u ≤ 2) (dv : arcDegree P.base.arcs v ≤ 2)
      (slack : pairSlack P.base u v) (s : Bool) : ∃ f : V → Fin 7,
        (∀ e ∈ P.base.arcs, paley (f e.1) (f e.2)) ∧ incident s (f u) (f v) := by
    cases s
    · exact directed hv hu ne.symm dv du (fun t ht hvt hut => slack t ht hut hvt)
    · exact directed hu hv ne du dv slack
  have da := deg P.a (by simp)
  have db := deg P.b (by simp)
  have dy := deg P.y (by simp)
  by_cases same : P.xa = P.xb
  · rcases cross with ay | by' | ⟨size,empty⟩
    · obtain ⟨f,hf,h⟩ := pick P.memA P.memY P.neAY da dy ay (!P.xa)
      obtain ⟨cx,cr,ha,hb,hx,hy⟩ := paley_splice (f P.a) (f P.b) (f P.y)
        P.xa P.xb P.rx P.ry (by simpa only [ite_eq_left same] using h)
      exact patch_restore P f hf cx cr ha hb hx hy
    · obtain ⟨f,hf,h⟩ := pick P.memB P.memY P.neBY db dy by' (!P.xb)
      obtain ⟨cx,cr,hb,ha,hx,hy⟩ := paley_splice (f P.b) (f P.a) (f P.y)
        P.xb P.xa P.rx P.ry (by simpa only [ite_eq_left same.symm] using h)
      exact patch_restore P f hf cx cr ha hb hx hy
    · have rx : P.r ≠ P.x := fun e => P.freshR (Finset.mem_insert.mpr (Or.inl e))
      have ry : P.r ≠ P.y := fun e => P.freshR (Finset.mem_insert_of_mem (e ▸ P.memY))
      have nx {v : V} (hv : v ∈ P.base.vertices) : v ≠ P.x := fun e => P.freshX (e ▸ hv)
      apply sparse_two_centres G P.x P.y (nx P.memY).symm
      intro e he
      have hc := P.permutation.mem_iff.mp he
      simp only [List.mem_cons] at hc
      rcases hc with rfl | rfl | rfl | rfl | hr
      · cases P.rx <;> simp [vertexArc,rx,ry]
      · cases P.ry <;> simp [vertexArc,rx,ry]
      · cases P.xa <;> simp [vertexArc,nx P.memA,P.neAY]
      · cases P.xb <;> simp [vertexArc,nx P.memB,P.neBY]
      · obtain ⟨h₁,h₂⟩ := P.base.ends e hr
        simp only [nx h₁,nx h₂,false_or]
        constructor
        · intro ey ey'
          have eq : e = (P.y,P.y) := Prod.ext ey ey'
          exact sparse_no_loop P.base P.y (eq ▸ hr)
        · intro ey
          by_contra ne
          have ab {v : V} (mem : v ∈ P.base.vertices) (ny : v ≠ P.y) :
              v ∈ ({P.a,P.b} : Finset V) := by
            rw [size] at mem
            simp only [Finset.mem_insert,Finset.mem_singleton] at mem ⊢
            exact mem.elim Or.inl (fun h => Or.inr (h.resolve_right ny))
          have pos : 0 < insideCount P.base.arcs {P.a,P.b} :=
            List.countP_pos_iff.mpr ⟨e,hr,by simpa only [decide_eq_true_eq] using And.intro (ab h₁ ne) (ab h₂ ey)⟩
          omega
  · obtain ⟨f,hf,h⟩ := pick P.memA P.memB P.neAB da db standard (!P.xa)
    obtain ⟨cx,cr,ha,hb,hx,hy⟩ := paley_splice (f P.a) (f P.b) (f P.y)
      P.xa P.xb P.rx P.ry (by simpa only [ite_eq_right same] using h)
    exact patch_restore P f hf cx cr ha hb hx hy

end Seven
