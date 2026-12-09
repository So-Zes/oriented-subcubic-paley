module

public import Draft.Core.ThetaChart

@[expose] public section

/-!
# The union of two pentagons with a common edge

In girth at least five the only further common vertices can lie next to
the same end of the common edge. One such coincidence gives a theta;
two force equality of the paths. With no coincidence their union has
the eight names used by the two-pentagon tables.
-/

namespace Seven.PentagonUnion

def six : PortTemplate 8 6 where
  inner := [(0,1),(0,2),(2,3),(3,4),(4,1),(0,5),(5,6),(6,7),(7,1)]
  spot := ![2,3,4,5,6,7]
  left := ![0,2,3,0,5,6]
  right := ![3,4,1,6,7,1]

def five : PortTemplate 9 5 where
  inner := [(0,1),(0,2),(2,3),(3,4),(4,1),(0,5),(5,6),(6,7),(7,1),(3,8),(6,8)]
  spot := ![2,4,5,7,8]
  left := ![0,3,0,6,3]
  right := ![3,1,6,1,6]

def NoTheta (G : Finset (ℕ × ℕ)) := ∀ v, ¬ TemplateCopy Theta.five.edges G v

variable {G : Finset (ℕ × ℕ)}

private theorem theta_of_names (u v z a b c d : ℕ) (nd : [u,v,z,a,b,c,d].Nodup)
    (uz : Nb G u z) (zv : Nb G z v) (ua : Nb G u a) (ab : Nb G a b) (bv : Nb G b v)
    (uc : Nb G u c) (cd : Nb G c d) (dv : Nb G d v) : ¬ NoTheta G := by
  let g : Fin 7 → ℕ := [u,v,z,a,b,c,d].get
  intro none
  apply none g
  refine ⟨List.nodup_iff_injective_get.1 nd,?_⟩
  intro e he
  have mem := List.mem_toFinset.1 he
  change e ∈ [(0,2),(2,1),(0,3),(3,4),(4,1),(0,5),(5,6),(6,1)] at mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

private theorem six_of_names (x y a b c d e f : ℕ) (nd : [x,y,a,b,c,d,e,f].Nodup)
    (xy : Nb G x y) (xa : Nb G x a) (ab : Nb G a b) (bc : Nb G b c) (cy : Nb G c y)
    (xd : Nb G x d) (de : Nb G d e) (ef : Nb G e f) (fy : Nb G f y) :
    ∃ v, TemplateCopy six.edges G v := by
  let g : Fin 8 → ℕ := [x,y,a,b,c,d,e,f].get
  refine ⟨g,List.nodup_iff_injective_get.1 nd,?_⟩
  intro z hz
  have mem := List.mem_toFinset.1 hz
  change z ∈ [(0,1),(0,2),(2,3),(3,4),(4,1),(0,5),(5,6),(6,7),(7,1)] at mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

theorem shared (girth : Girth5 G) (theta : NoTheta G) {x y a b c d e f : ℕ} (xy : Nb G x y)
    (p : PentPath G x a b c y) (q : PentPath G x d e f y) :
    (a = d ∧ b = e ∧ c = f) ∨ ∃ v, TemplateCopy six.edges G v := by
  obtain ⟨nd,xa,ab,bc,cy⟩ := p
  obtain ⟨nd',xd,de,ef,fy⟩ := q
  simp only [List.nodup_cons,List.mem_cons,not_or] at nd nd'
  have ae : a ≠ e := by rintro rfl; exact girth.three _ _ _ xd de xa
  have db : d ≠ b := by rintro rfl; exact girth.three _ _ _ xa ab xd
  have af : a ≠ f := by rintro rfl; exact girth.three _ _ _ xa fy xy
  have dc : d ≠ c := by rintro rfl; exact girth.three _ _ _ xd cy xy
  have ce : c ≠ e := by rintro rfl; exact girth.three _ _ _ ef fy cy
  have fb : f ≠ b := by rintro rfl; exact girth.three _ _ _ bc cy fy
  have be (eq : b = e) : a = d ∧ c = f := by
    subst e
    exact ⟨girth.unique (by grind) xa ab.symm xd de.symm,
      girth.unique (by grind) cy.symm bc fy.symm ef⟩
  by_cases mid : b = e
  · exact Or.inl ⟨(be mid).1,mid,(be mid).2⟩
  by_cases ad : a = d
  · subst d
    have cf : c ≠ f := by
      rintro rfl
      exact mid (girth.unique (by grind) ab bc.symm de ef.symm)
    apply False.elim
    apply theta_of_names a y x b c e f _ xa.symm xy ab bc cy de ef fy theta
    simp only [List.nodup_cons,List.mem_cons,not_or]
    grind
  by_cases cf : c = f
  · subst f
    apply False.elim
    apply theta_of_names c x y b a e d _ cy xy.symm bc.symm ab.symm xa.symm ef.symm de.symm xd.symm theta
    simp only [List.nodup_cons,List.mem_cons,not_or]
    grind
  right
  apply six_of_names x y a b c d e f _ xy xa ab bc cy xd de ef fy
  simp only [List.nodup_cons,List.mem_cons,not_or]
  grind

end Seven.PentagonUnion
