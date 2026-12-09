module

public import Draft.Lemmas.L20f_LowVertex
public import Draft.Lemmas.L20h_VertexUpdate
public import Draft.Lemmas.L20i_ThreePath
public import Draft.Lemmas.L20j_SplicePatch

@[expose] public section

namespace Seven

/-- A low vertex peels, lies on a freely extendible three-edge path or a triangle,
or forms a three-port splice together with one of its neighbours. -/
theorem find_splice_patch {V : Type*} [DecidableEq V] (G : SparseInstance V)
    (ih : G.SmallerMaps) : G.Maps ∨ Nonempty (SplicePatch G) := by
  classical
  by_cases empty : G.vertices = ∅
  · left
    exact ⟨fun _ => 0, fun e he => by simpa [empty] using (G.ends e he).1⟩
  obtain ⟨r,hr,dr⟩ := sparse_low_vertex G (Finset.nonempty_iff_ne_empty.mpr empty)
  obtain ⟨R⟩ := sparse_vertex_split G r hr
  have ltR : R.rest.vertices ⊂ G.vertices := R.vertexSet ▸ Finset.erase_ssubset hr
  obtain ⟨f,hf⟩ := ih R.rest ltR
  have shape (ps : List (Bool × V)) (len : ps.length ≤ 2) :
      (∃ p, ∀ t ∈ ps, t = p) ∨ (∃ p q, ps = [p,q]) := by
    cases ps with
    | nil => exact Or.inl ⟨(false,r), by simp⟩
    | cons p tail =>
      cases tail with
      | nil => exact Or.inl ⟨p, by simp⟩
      | cons q rest =>
        obtain rfl : rest = [] := List.length_eq_zero_iff.mp (by simpa using len)
        exact Or.inr ⟨p,q,rfl⟩
  rcases shape R.ports (R.length_eq ▸ dr) with ⟨⟨s,w⟩,all⟩ | ⟨⟨rx,x⟩,⟨ry,y⟩,ps⟩
  · left
    obtain ⟨c,_,hc,_,_⟩ := paley_three_path (f w) 0 s false false
    exact ⟨_, split_update R f c hf (by intro p hp; rw [all p hp]; exact hc)⟩
  have mx := R.endpoints (rx,x) (by simp [ps])
  have my := R.endpoints (ry,y) (by simp [ps])
  change x ∈ R.rest.vertices at mx
  change y ∈ R.rest.vertices at my
  have xny : x ≠ y := by simpa [ps] using R.different
  have xnr : x ≠ r := (Finset.mem_erase.mp (R.vertexSet ▸ mx)).1
  have pr : G.arcs.Perm (vertexArc r (rx,x) :: vertexArc r (ry,y) :: R.rest.arcs) := by
    simpa [ps] using R.permutation
  have degree : arcDegree G.arcs x = arcDegree R.rest.arcs x + 1 := by
    unfold arcDegree
    rw [pr.countP_eq _,pr.countP_eq _]
    cases rx <;> cases ry <;> simp [vertexArc,Ne.symm xnr,Ne.symm xny] <;> omega
  have dx := G.degree_le x
  obtain ⟨X⟩ := sparse_vertex_split R.rest x mx
  have ltX : X.rest.vertices ⊂ R.rest.vertices := X.vertexSet ▸ Finset.erase_ssubset mx
  have restore (g : V → Fin 7) (hg : ∀ e ∈ R.rest.arcs, paley (g e.1) (g e.2))
      (c : Fin 7) (h₁ : incident rx (g x) c) (h₂ : incident ry (g y) c) : G.Maps := by
    refine ⟨_,split_update R g c hg ?_⟩
    intro p hp
    simp [ps] at hp
    rcases hp with rfl | rfl
    · exact h₁
    · exact h₂
  rcases shape X.ports (by rw [X.length_eq]; omega) with ⟨⟨s,a⟩,all⟩ | ⟨⟨xa,a⟩,⟨xb,b⟩,qs⟩
  · left
    obtain ⟨g,hg⟩ := ih X.rest (lt_trans ltX ltR)
    obtain ⟨cx,cr,ha,hx,hy⟩ := paley_three_path (g a) (g y) s rx ry
    have mid := split_update X g cx hg (by intro p hp; rw [all p hp]; exact ha)
    exact restore _ mid cr (by simpa using hx) (by simpa [Ne.symm xny] using hy)
  have near (s : Bool) (hs : (s,y) ∈ X.ports) : G.Maps := by
    have memArc : vertexArc x (s,y) ∈ R.rest.arcs := X.permutation.mem_iff.mpr
      (List.mem_append_left _ (List.mem_map_of_mem hs))
    have arc := hf _ memArc
    have diff : f x ≠ f y := by
      intro eq
      have h : paley (f y) (f y) := by cases s <;> simpa [vertexArc,eq] using arc
      exact paley_extension.1.1 _ _ h h
    obtain ⟨c,h₁,h₂⟩ := paley_extension.2 _ _ diff rx ry
    exact restore f hf c h₁ h₂
  by_cases ay : a = y
  · exact Or.inl (near xa (by simp [qs,ay]))
  by_cases by' : b = y
  · exact Or.inl (near xb (by simp [qs,by']))
  right
  have px : R.rest.arcs.Perm (vertexArc x (xa,a) :: vertexArc x (xb,b) :: X.rest.arcs) := by
    simpa [qs] using X.permutation
  have vr : insert r R.rest.vertices = G.vertices := R.vertexSet ▸ Finset.insert_erase hr
  have vx : insert x X.rest.vertices = R.rest.vertices := X.vertexSet ▸ Finset.insert_erase mx
  refine ⟨⟨X.rest,r,x,y,a,b,rx,ry,xa,xb,?_,?_,?_,?_,?_,?_,?_,ay,by',?_⟩⟩
  · rw [vx,vr]
  · rw [vx,R.vertexSet]
    exact Finset.notMem_erase _ _
  · rw [X.vertexSet]
    exact Finset.notMem_erase _ _
  · rw [X.vertexSet]
    exact Finset.mem_erase.mpr ⟨Ne.symm xny,my⟩
  · exact X.endpoints (xa,a) (by simp [qs])
  · exact X.endpoints (xb,b) (by simp [qs])
  · simpa [qs] using X.different
  · exact pr.trans ((px.cons _).cons _)

end Seven
