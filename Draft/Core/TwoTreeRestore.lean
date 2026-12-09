module

public import Draft.Core.TwoTreeClaw
public import Draft.Core.TwoLeafColours
public import Draft.Parts.Arcs.Patch

@[expose] public section

/-!
# Restoring the four smoothed arms of an adjacent pair

Only the orientation of each site's contact with an arm, and the sign of
the edge between the sites, constrain their colours. The argument works
for all choices of those signs.
-/

namespace Seven.TwoTreeClaw
variable {G : Finset (ℕ × ℕ)} {p : TwoTreeClaw G}

theorem Surgery.restore (m : p.Surgery) (o : Oriented G) (girth : Girth5 G)
    (map : Maps m.family.graph) : Maps G := by
  obtain ⟨f,valid⟩ := map
  let A := m.family
  let q (i j : Bool) := f (A.left (p.arm (i,j)))
  let r (i j : Bool) := f (A.right (p.arm (i,j)))
  let s (i j : Bool) := dir G (p.arm (i,j)) (p.site i)
  let d := dir G (p.site false) (p.site true)
  have armIn (e : Bool × Bool) : p.arm e ∈ A.arms := m.all_arms ▸ p.arm_mem e
  have marked (i j : Bool) : paley (r i j) (q i j) :=
    valid (A.edge (p.arm (i,j))) (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (armIn (i,j))))
  obtain ⟨c,mid,allowed⟩ := choose_two_leaf_labels q r s d marked
  choose label leg using allowed
  let C := Finset.univ.image p.site
  let route (a : ℕ) := Function.invFun p.arm a
  let paint (a : ℕ) := if a ∈ p.arms then label (route a).1 (route a).2
    else if a ∈ C then c (Function.invFun p.site a) else f a
  have atArm (i j : Bool) : paint (p.arm (i,j)) = label i j := by
    simp [paint,p.arm_mem,route,Function.leftInverse_invFun (p.arm_inj girth) (i,j)]
  have not_arm (b : Bool) : p.site b ∉ p.arms := by
    intro h
    obtain ⟨⟨i,j⟩,_,eq⟩ := Finset.mem_image.1 h
    exact p.site_arm o i b j eq.symm
  have atSite (b : Bool) : paint (p.site b) = c b := by
    have mem : p.site b ∈ C := Finset.mem_image_of_mem _ (Finset.mem_univ b)
    simp [paint,not_arm,mem,Function.leftInverse_invFun (p.site_inj o) b]
  have outside (a : ℕ) (out : a ∉ p.deleted) : paint a = f a := by
    have ac : a ∉ C := fun h => out (Finset.mem_union_left _ h)
    have arm : a ∉ p.arms := fun h => out (Finset.mem_union_right _ h)
    simp [paint,ac,arm]
  have at_leg (i j : Bool) (w : ℕ) (b : Bool) (e : SArc G b (p.arm (i,j)) w) :
      incident b (paint (p.arm (i,j))) (paint w) := by
    rw [atArm]
    obtain ⟨first,second,spoke⟩ := leg i j
    rcases ((m.legs i j).nb w).1 e.nb with rfl | rfl | rfl
    · rw [atSite,e.eq_dir o]
      exact spoke
    · rw [e.unique o (sarc_false.2 (A.incoming _ (armIn _))), outside _ (A.left_out _ (armIn _))]
      exact incident_false.2 first
    · rw [e.unique o (sarc_true.2 (A.outgoing _ (armIn _))), outside _ (A.right_out _ (armIn _))]
      exact incident_true.2 second
  have centre (i : Bool) : incident (dir G (p.site i) (p.site (!i))) (c i) (c (!i)) := by
    cases i
    · exact mid
    · have rev : SArc G (!d) (p.site true) (p.site false) := (sarc_dir (p.edge false)).symm
      change incident (dir G (p.site true) (p.site false)) (c true) (c false)
      rw [← rev.eq_dir o]
      exact incident_not.2 mid
  have at_pivot (i : Bool) {w : ℕ} (hw : w ∉ p.arms) {b : Bool} (e : SArc G b (p.site i) w) :
      incident b (paint (p.site i)) (paint w) := by
    rcases ((p.stars i).nb w).1 e.nb with rfl | rfl | rfl
    · rw [atSite,atSite,e.eq_dir o]
      exact centre i
    · exact False.elim (hw (p.arm_mem _))
    · exact False.elim (hw (p.arm_mem _))
  refine ⟨paint,qmap_iff_sarc.2 (fun u w b edge => ?_)⟩
  by_cases hu : u ∈ p.arms
  · obtain ⟨⟨i,j⟩,_,rfl⟩ := Finset.mem_image.1 hu
    exact at_leg i j w b edge
  by_cases hw : w ∈ p.arms
  · obtain ⟨⟨i,j⟩,_,rfl⟩ := Finset.mem_image.1 hw
    exact incident_not.1 (at_leg i j u (!b) edge.symm)
  by_cases cu : u ∈ C
  · obtain ⟨i,_,rfl⟩ := Finset.mem_image.1 cu
    exact at_pivot i hw edge
  by_cases cw : w ∈ C
  · obtain ⟨i,_,rfl⟩ := Finset.mem_image.1 cw
    exact incident_not.1 (at_pivot i hu edge.symm)
  have left : u ∉ p.deleted := fun h => (Finset.mem_union.1 h).elim cu hu
  have right : w ∉ p.deleted := fun h => (Finset.mem_union.1 h).elim cw hw
  rw [outside _ left,outside _ right]
  have old : QMap (del G p.deleted) f := valid.mono Finset.subset_union_left
  exact old.sarc (sarc_del.2 ⟨edge,left,right⟩)

end Seven.TwoTreeClaw
