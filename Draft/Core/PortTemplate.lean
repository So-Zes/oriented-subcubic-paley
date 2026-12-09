module

public import Draft.Core.InducedTemplate
public import Draft.Core.Induction
public import Draft.Parts.Arcs.Patch

@[expose] public section

/-!
# Reading ports of girth-five cubic patches

The inner graph is induced by the short-path test. At a site having two
specified neighbours its third neighbour is outside, and all other sites
are already saturated. This yields the hypotheses of the patching lemma
even when two exterior names coincide.
-/

namespace Seven

structure PortTemplate (k m : ℕ) where
  inner : List (Fin k × Fin k)
  spot : Fin m → Fin k
  left : Fin m → Fin k
  right : Fin m → Fin k

namespace PortTemplate

variable {k m : ℕ} (P : PortTemplate k m)

def edges := P.inner.toFinset
def spokes := (List.finRange m).map fun i => (P.spot i,i)

structure Degrees : Prop where
  sides : ∀ i, P.left i ≠ P.right i ∧ ∀ a, Nb P.edges (P.spot i) a ↔ a = P.left i ∨ a = P.right i
  full : ∀ i, (∀ j, i ≠ P.spot j) → ∃ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
    Nb P.edges i a ∧ Nb P.edges i b ∧ Nb P.edges i c

structure Valid : Prop where
  toDegrees : P.Degrees
  near : ∀ i j, i = j ∨ Nb P.edges i j ∨ ShortAlternative P.edges i j

variable {P} {G : Finset (ℕ × ℕ)} {v : Fin k → ℕ}

structure Chart (P : PortTemplate k m) (G : Finset (ℕ × ℕ)) (v : Fin k → ℕ) (p : Fin m → ℕ) : Prop where
  patch : Patch G v p P.inner P.spokes
  contact : ∀ i, Nb G (v (P.spot i)) (p i)
  subset : range v ⊆ supp G

theorem Chart.outerAt {p : Fin m → ℕ} (q : P.Chart G v p) (i : Fin m) : OuterAt G (range v) (p i) := by
  refine ⟨?_,v (P.spot i),mem_range.2 ⟨_,rfl⟩,(q.contact i).symm⟩
  rintro h
  obtain ⟨j,eq⟩ := mem_range.1 h
  exact q.patch.outer j i eq.symm

theorem Chart.size {p : Fin m → ℕ} (q : P.Chart G v p) : (range v).card = k := by
  rw [range, Finset.card_image_of_injective _ q.patch.inj,Finset.card_univ,Fintype.card_fin]

theorem exists_chart_of_induced (valid : P.Degrees) (graph : C4C G)
    (copy : TemplateCopy P.edges G v) (induced : ∀ {i j}, Nb G (v i) (v j) → Nb P.edges i j) : ∃ p, P.Chart G v p := by
  have sides (i : Fin m) := valid.sides i
  have ln (i : Fin m) : Nb G (v (P.spot i)) (v (P.left i)) :=
    copy.nb (((sides i).2 _).2 (Or.inl rfl))
  have rn (i : Fin m) : Nb G (v (P.spot i)) (v (P.right i)) :=
    copy.nb (((sides i).2 _).2 (Or.inr rfl))
  choose p st using fun i => exists_star₂ graph.oriented (graph.cubic _ (ln i).left_mem)
    (ln i) (rn i) (copy.1.ne (sides i).1)
  have outside (i : Fin k) (j : Fin m) : p j ≠ v i := by
    intro eq
    have edge := induced (eq ▸ (st j).nb₃)
    rcases ((sides j).2 _).1 edge with rfl | rfl
    · exact (st j).ac eq.symm
    · exact (st j).bc eq.symm
  have edgeList {i j : Fin k} (e : Nb P.edges i j) : (i,j) ∈ P.inner ∨ (j,i) ∈ P.inner := by
    simpa only [Nb,edges,List.mem_toFinset] using e
  have full (i : Fin k) (off : ∀ j, i ≠ P.spot j) : ∃ a b c,
      Star G (v i) (v a) (v b) (v c) ∧ Nb P.edges i a ∧ Nb P.edges i b ∧ Nb P.edges i c := by
    obtain ⟨a,b,c,ab,ac,bc,ia,ib,ic⟩ := valid.full i off
    exact ⟨a,b,c,star_of_three graph.oriented (graph.cubic _ (copy.nb ia).left_mem).le
      (copy.1.ne ab) (copy.1.ne ac) (copy.1.ne bc) (copy.nb ia) (copy.nb ib) (copy.nb ic),ia,ib,ic⟩
  refine ⟨p,⟨⟨copy.1,outside,?_⟩,fun i => (st i).nb₃,?_⟩⟩
  · intro i w hw
    by_cases atPort : ∃ j, i = P.spot j
    · obtain ⟨j,rfl⟩ := atPort
      rcases ((st j).nb _).1 hw with eq | eq | eq
      · exact Or.inl ⟨_,eq,edgeList (((sides j).2 _).2 (Or.inl rfl))⟩
      · exact Or.inl ⟨_,eq,edgeList (((sides j).2 _).2 (Or.inr rfl))⟩
      · exact Or.inr ⟨_,eq,List.mem_map.2 ⟨j,List.mem_finRange _,rfl⟩⟩
    · obtain ⟨a,b,c,star,ia,ib,ic⟩ := full i (fun j eq => atPort ⟨j,eq⟩)
      rcases (star.nb _).1 hw with eq | eq | eq
      · exact Or.inl ⟨_,eq,edgeList ia⟩
      · exact Or.inl ⟨_,eq,edgeList ib⟩
      · exact Or.inl ⟨_,eq,edgeList ic⟩
  · intro a ha
    obtain ⟨i,rfl⟩ := mem_range.1 ha
    by_cases atPort : ∃ j, i = P.spot j
    · obtain ⟨j,rfl⟩ := atPort
      exact (st j).mem_supp
    · obtain ⟨_,_,_,star,_⟩ := full i (fun j eq => atPort ⟨j,eq⟩)
      exact star.mem_supp

theorem exists_chart (valid : P.Valid) (graph : C4C G) (girth : Girth5 G)
    (copy : TemplateCopy P.edges G v) : ∃ p, P.Chart G v p :=
  exists_chart_of_induced valid.toDegrees graph copy (copy.induced girth valid.near).1

/-- Test whether two ports can have the same name by a path inside the patch. -/
theorem Chart.separated {p : Fin m → ℕ} (q : P.Chart G v p) (copy : TemplateCopy P.edges G v)
    (girth : Girth5 G) {i j : Fin m} (ij : P.spot i ≠ P.spot j)
    (short : Nb P.edges (P.spot i) (P.spot j) ∨
      ∃ a, Nb P.edges (P.spot i) a ∧ Nb P.edges a (P.spot j)) : p i ≠ p j :=
  copy.port_ne girth ij (q.contact i) (q.contact j) (fun a => q.patch.outer a i) short

end PortTemplate
end Seven
