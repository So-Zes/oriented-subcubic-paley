module

public import Draft.Core.LegPorts
public import Draft.Core.RunChoice

@[expose] public section

/-!
# Indexing physical runs on the selected legs

A run keeps the directed pair of arm vertices as its key. Its two sites
are distinct by triangle-freeness and neither can be the branch, whose
three neighbours all lie in the tree.
-/

namespace Seven

variable {G : Finset (ℕ × ℕ)} {K : Finset ℕ} {nodes : List ℕ}

/-- The actual directed middle arcs whose arms are both visible. -/
def legPairs (G : Finset (ℕ × ℕ)) (K : Finset ℕ) (nodes : List ℕ) : Finset (ℕ × ℕ) :=
  G.filter fun e => e.1 ∈ legArms G K nodes ∧ e.2 ∈ legArms G K nodes

/-- Choose a visible owner. Either end of a physical run has just one. -/
noncomputable def armOwner (G : Finset (ℕ × ℕ)) (nodes : List ℕ) (a : ℕ) : ℕ := by
  classical
  exact if h : ∃ z ∈ nodes, Nb G a z then Classical.choose h else 0

theorem armOwner_spec {a : ℕ} (h : a ∈ legArms G K nodes) :
    armOwner G nodes a ∈ nodes ∧ Nb G a (armOwner G nodes a) := by
  have ex := (mem_legArms.1 h).2
  simp only [armOwner, dite_eq_left ex]
  exact Classical.choose_spec ex

theorem TreeRoute.physical_pair (route : TreeRoute G K nodes) {e : ℕ × ℕ} (he : e ∈ legPairs G K nodes) :
    ArmRun G K (armOwner G nodes e.1) e.1 e.2 (armOwner G nodes e.2) := by
  obtain ⟨arc,ha,hb⟩ := Finset.mem_filter.1 he
  obtain ⟨hu,au⟩ := armOwner_spec ha
  obtain ⟨hv,bv⟩ := armOwner_spec hb
  exact ⟨route.inside _ hu, route.inside _ hv, (mem_legArms.1 ha).1, (mem_legArms.1 hb).1, au, arc, bv⟩

theorem TreeBranch.owner_ne {b a : ℕ} (branch : TreeBranch G K b) (arm : a ∈ legArms G K nodes) :
    armOwner G nodes a ≠ b := by
  intro eq
  have nb : Nb G b a := eq ▸ (armOwner_spec arm).2.symm
  obtain ⟨x,hx,y,hy,z,hz,star⟩ := branch
  have out := (mem_legArms.1 arm).1
  rcases (star.nb a).1 nb with i | i | i
  · exact out (i ▸ hx)
  · exact out (i ▸ hy)
  · exact out (i ▸ hz)

noncomputable def armPosition (G : Finset (ℕ × ℕ)) (nodes : List ℕ) (a : ℕ) : ℕ :=
  nodes.idxOf (armOwner G nodes a)

theorem armPosition_lt {a : ℕ} (arm : a ∈ legArms G K nodes) : armPosition G nodes a < nodes.length :=
  List.idxOf_lt_length_of_mem (armOwner_spec arm).1

/-- The graph supplies every condition of the word-side run-index choice. -/
noncomputable def TreeLegs.runIndex {u v : ℕ} {mid : List ℕ} {choice : Option (ℕ × ℕ)}
    (legs : TreeLegs G K u v mid choice) (girth : Girth5 G) : RunIndex (ℕ × ℕ) := by
  let nodes := u :: (mid ++ [v])
  let pos := armPosition G nodes
  refine { runs := legPairs G K nodes
           lo := fun e => min (pos e.1) (pos e.2)
           hi := fun e => max (pos e.1) (pos e.2)
           length := mid.length + 1
           branch := choice.map (fun pair => nodes.idxOf pair.1)
           ordered := ?_
           bound := ?_
           away := ?_ }
  · intro e he
    obtain ⟨_,ha,_⟩ := Finset.mem_filter.1 he
    apply min_lt_max.2
    intro eq
    exact (legs.route.physical_pair he).different_sites girth ((List.idxOf_inj (armOwner_spec ha).1).1 eq)
  · intro e he
    obtain ⟨_,ha,hb⟩ := Finset.mem_filter.1 he
    have a := armPosition_lt ha
    have b := armPosition_lt hb
    change armPosition G nodes e.1 < (u :: (mid ++ [v])).length at a
    change armPosition G nodes e.2 < (u :: (mid ++ [v])).length at b
    simp only [List.length_append, List.length_cons, List.length_nil] at a b
    exact max_le (by dsimp only [pos]; omega) (by dsimp only [pos]; omega)
  · intro index at_branch e he
    cases choice with
    | none => simp at at_branch
    | some pair =>
      obtain ⟨b,p⟩ := pair
      have at_b : nodes.idxOf b = index := Option.some.inj at_branch
      obtain ⟨_,ha,hb⟩ := Finset.mem_filter.1 he
      have branch := legs.shape.2.2.2.2.1
      have avoid (x : ℕ) (hx : x ∈ legArms G K nodes) : pos x ≠ index := by
        intro bad
        exact branch.owner_ne hx ((List.idxOf_inj (armOwner_spec hx).1).1 (bad.trans at_b.symm))
      rcases le_total (pos e.1) (pos e.2) with first | second
      · exact ⟨by simpa [min_eq_left first] using avoid _ ha, by simpa [max_eq_right first] using avoid _ hb⟩
      · exact ⟨by simpa [min_eq_right second] using avoid _ hb, by simpa [max_eq_left second] using avoid _ ha⟩

/-- The chosen indices of a paired arm are the indices of any reported physical sites. -/
theorem TreeRoute.reported_sites {u a b v : ℕ} (route : TreeRoute G K nodes)
    (hu : u ∈ nodes) (hv : v ∈ nodes) (run : ArmRun G K u a b v) (clean : NoGoodRun G K)
    (o : Oriented G) (d : Subcubic G) (tree : ClosedBlockingTree G K) :
    (a,b) ∈ legPairs G K nodes ∧ armOwner G nodes a = u ∧ armOwner G nodes b = v := by
  have ha : a ∈ legArms G K nodes := mem_legArms.2 ⟨run.leftOut,u,hu,run.left⟩
  have hb : b ∈ legArms G K nodes := mem_legArms.2 ⟨run.rightOut,v,hv,run.right⟩
  obtain ⟨only₁,only₂⟩ := run.only_sites clean o d tree
  exact ⟨Finset.mem_filter.2 ⟨run.middle,ha,hb⟩,
    only₁ _ (route.inside _ (armOwner_spec ha).1) (armOwner_spec ha).2,
    only₂ _ (route.inside _ (armOwner_spec hb).1) (armOwner_spec hb).2⟩

end Seven
