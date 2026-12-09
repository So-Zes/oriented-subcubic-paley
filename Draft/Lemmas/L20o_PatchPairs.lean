module

public import Draft.Lemmas.L19_SparseCrossing
public import Draft.Lemmas.L20l_PatchCounts
public import Draft.Lemmas.L20n_EraseOverlap

@[expose] public section

namespace Seven

/-- A primitive splice admits the standard pair, and at least one crossed pair
unless its entire remainder consists of the three ports without an a-b edge. -/
theorem patch_pairs {V : Type*} [DecidableEq V] {G : SparseInstance V} (P : SplicePatch G)
    (primitive : ∀ s : Finset V, s ⊂ G.vertices → cutDeficit G.arcs s = 3 → s.card ≤ 1) :
    pairSlack P.base P.a P.b ∧ (pairSlack P.base P.a P.y ∨ pairSlack P.base P.b P.y ∨
      (P.base.vertices = {P.a,P.b,P.y} ∧ insideCount P.base.arcs {P.a,P.b} = 0)) := by
  classical
  obtain ⟨degrees,counts⟩ := patch_counts P
  have rg : P.r ∈ G.vertices := by rw [P.vertexSet]; exact Finset.mem_insert_self _ _
  have xg : P.x ∈ G.vertices := by rw [P.vertexSet]; simp
  have rx : P.r ≠ P.x := fun h => P.freshR (Finset.mem_insert.mpr (Or.inl h))
  have rb : P.r ∉ P.base.vertices := fun h => P.freshR (Finset.mem_insert_of_mem h)
  have baseSub : P.base.vertices ⊆ G.vertices := by
    rw [P.vertexSet]
    exact (Finset.subset_insert _ _).trans (Finset.subset_insert _ _)
  have baseLt := (Finset.ssubset_iff_of_subset baseSub).mpr ⟨P.r,rg,rb⟩
  have large {s : Finset V} {u v : V} (ne : u ≠ v) (hu : u ∈ s) (hv : v ∈ s) : 2 ≤ s.card := by
    have h := Finset.card_le_card (Finset.insert_subset hu (Finset.singleton_subset_iff.mpr hv))
    simpa [Finset.card_pair ne] using h
  have four {s : Finset V} (hs : s ⊂ G.vertices) {u v : V} (ne : u ≠ v)
      (hu : u ∈ s) (hv : v ∈ s) : 4 ≤ cutDeficit G.arcs s := by
    have small := G.sparse s hs.1 ⟨u,hu⟩
    have big := large ne hu hv
    by_contra! h
    have one := primitive s hs (by omega)
    omega
  have standard : pairSlack P.base P.a P.b := by
    intro s hs ha hb
    have sub := Finset.insert_subset xg (hs.trans baseSub)
    have rs : P.r ∉ s := fun h => rb (hs h)
    have miss : P.r ∉ insert P.x s := by simp [rx,rs]
    have ds := four ((Finset.ssubset_iff_of_subset sub).mpr ⟨P.r,rg,miss⟩) P.neAB
      (Finset.mem_insert_of_mem ha) (Finset.mem_insert_of_mem hb)
    rw [(counts s hs).2.1 ha hb] at ds
    omega
  refine ⟨standard, ?_⟩
  by_cases ay : pairSlack P.base P.a P.y
  · exact Or.inl ay
  by_cases by' : pairSlack P.base P.b P.y
  · exact Or.inr (Or.inl by')
  right; right
  have blocked {v : V} (ne : v ≠ P.y) (no : ¬pairSlack P.base v P.y) :
      ∃ s ⊆ P.base.vertices, v ∈ s ∧ P.y ∈ s ∧ cutDeficit G.arcs s = 4 := by
    unfold pairSlack at no
    push Not at no
    obtain ⟨s,hs,hv,hy,lo⟩ := no
    have hi := four (Finset.ssubset_of_subset_of_ssubset hs baseLt) ne hv hy
    rw [← (counts s hs).1] at lo
    exact ⟨s,hs,hv,hy,by omega⟩
  obtain ⟨s,hs,ha,hy,ds⟩ := blocked P.neAY ay
  obtain ⟨t,ht,hb,hy',dt⟩ := blocked P.neBY by'
  let U := s ∪ t
  have hU : U ⊆ P.base.vertices := Finset.union_subset hs ht
  have ua : P.a ∈ U := Finset.mem_union_left _ ha
  have ub : P.b ∈ U := Finset.mem_union_right _ hb
  have uy : P.y ∈ U := Finset.mem_union_left _ hy
  have fullSub := Finset.insert_subset rg (Finset.insert_subset xg (hU.trans baseSub))
  have whole := G.sparse _ fullSub (Finset.insert_nonempty _ _)
  have plus := (counts U hU).2.2 ua ub uy
  have hu5 : 5 ≤ cutDeficit G.arcs U := by rw [(counts U hU).1]; omega
  have eqOne (z : Finset V) (hz : z ⊂ G.vertices) (dz : cutDeficit G.arcs z = 3) :
      z.card = 1 := by
    have nonempty : z.Nonempty := by
      by_contra! emp
      simp [emp,cutDeficit,insideCount] at dz
    have pos := Finset.card_pos.mpr nonempty
    have one := primitive z hz dz
    omega
  obtain ⟨five,inter⟩ := sparse_crossing G.arcs G.sparse eqOne
    (Finset.ssubset_of_subset_of_ssubset hs baseLt) hy hy' ds dt hu5
  change cutDeficit G.arcs U = 5 at five
  have wholeEq : insert P.r (insert P.x U) = G.vertices := by
    by_contra h
    have four' := four (Finset.ssubset_iff_subset_ne.mpr ⟨fullSub,h⟩) P.neAB
      (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ua))
      (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ub))
    rw [← (counts U hU).1, five] at plus
    omega
  have baseEq : P.base.vertices = U := by
    apply Finset.Subset.antisymm _ hU
    intro v hv
    have h := baseSub hv
    have vx : v ≠ P.x := fun e => P.freshX (e ▸ hv)
    have vr : v ≠ P.r := fun e => rb (e ▸ hv)
    rw [←wholeEq] at h
    simpa [vx,vr] using h
  have hsa := Finset.mem_erase.mpr ⟨P.neAY,ha⟩
  have htb := Finset.mem_erase.mpr ⟨P.neBY,hb⟩
  have es := (Finset.erase_subset P.y s).trans hs
  have et := (Finset.erase_subset P.y t).trans ht
  have sa3 := P.base.sparse _ es ⟨P.a,hsa⟩
  have tb3 := P.base.sparse _ et ⟨P.b,htb⟩
  have upper := erase_overlap_deficit P.base.arcs s t P.y inter
  rw [← (counts s hs).1, ← (counts t ht).1, ds, dt] at upper
  have deg := degrees P.y (by simp)
  have single {S : Finset V} {v : V} (hS : S ⊆ P.base.vertices) (hv : v ∈ S)
      (three : cutDeficit P.base.arcs S = 3) : S = {v} := by
    have cap := primitive S (Finset.ssubset_of_subset_of_ssubset hS baseLt) ((counts S hS).1.trans three)
    exact (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hv) (by simpa)).symm
  have as := single es hsa (by omega)
  have bs := single et htb (by omega)
  have sEq := Finset.insert_erase hy
  have tEq := Finset.insert_erase hy'
  rw [as] at sEq
  rw [bs] at tEq
  constructor
  · rw [baseEq]
    dsimp [U]
    rw [←sEq,←tEq]
    ext v
    simp only [Finset.mem_union,Finset.mem_insert,Finset.mem_singleton]
    tauto
  · have sub := Finset.insert_subset P.memA (Finset.singleton_subset_iff.mpr P.memB)
    have d := standard _ sub (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    have card : ({P.a,P.b} : Finset V).card ≤ 2 := Finset.card_le_two
    unfold cutDeficit at d
    omega

end Seven
