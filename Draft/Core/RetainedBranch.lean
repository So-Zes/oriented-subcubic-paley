module

public import Draft.Core.LegPorts

@[expose] public section

/-!
# The retained neighbour at the branch in §11

It touches the selected path only at the branch. If an arm also touched it,
it would be a mixed leaf, so the tree would be the four-vertex claw. The
two tree contacts of the arm would then complete a four-cycle.
-/

namespace Seven

variable {G : Finset (ℕ × ℕ)} {K : Finset ℕ} {u v b p : ℕ} {mid : List ℕ}

theorem TreeBranch.neighbour_mem {b w : ℕ} (branch : TreeBranch G K b) (bw : Nb G b w) : w ∈ K := by
  obtain ⟨x,hx,y,hy,z,hz,star⟩ := branch
  rcases (star.nb w).1 bw with e | e | e
  · exact e ▸ hx
  · exact e ▸ hy
  · exact e ▸ hz

theorem TreeBranch.claw_neighbour {b w : ℕ} (ctx : TreeContext G K) (branch : TreeBranch G K b)
    (hb : b ∈ K) (hw : w ∈ K) (small : K.card = 4) (wb : w ≠ b) : Nb G b w := by
  obtain ⟨x,hx,y,hy,z,hz,star⟩ := branch
  have four : ({b,x,y,z} : Finset ℕ).card = 4 := by
    simp [ctx.oriented.ne_of_nb star.nb₁, ctx.oriented.ne_of_nb star.nb₂,
      ctx.oriented.ne_of_nb star.nb₃, star.ab, star.ac, star.bc]
  have eq : {b,x,y,z} = K := by
    apply Finset.eq_of_subset_of_card_le _ (four ▸ small.le)
    intro i hi
    simp only [Finset.mem_insert,Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl | rfl <;> assumption
  rw [← eq] at hw
  simp only [Finset.mem_insert,Finset.mem_singleton] at hw
  exact (star.nb w).2 (hw.resolve_left wb)

theorem TreeContext.leaf_of_mixed {p : ℕ} (ctx : TreeContext G K) (many : 1 < K.card)
    (hp : p ∈ K) (mixed : ¬ Pure G p) : TreeLeaf G K p := by
  obtain ⟨t,ht,pt,unique⟩ := ctx.tree.mixed_leaf ctx.oriented ctx.cubic many hp mixed
  exact ⟨t,ht,pt.nb,fun w hw pw => unique w (ctx.induced hp hw pw).1⟩

theorem TreeLegs.retained_only (legs : TreeLegs G K u v mid (some (b,p))) (ctx : TreeContext G K)
    {z : ℕ} (hz : z ∈ u :: (mid ++ [v])) (pz : Nb G p z) : z = b := by
  obtain ⟨_,hp,out,_,_,_,away⟩ := legs.shape
  rcases List.mem_cons.1 hz with eq | later
  · subst z
    exact False.elim (out (legs.route.leaf_neighbour_mem legs.left hp pz.symm))
  rcases List.mem_append.1 later with inside | last
  · by_contra ne
    obtain ⟨i,j,triple⟩ := triple_at_site (u := u) (v := v) inside
    rcases legs.route.interior_neighbour ctx triple (away z inside ne) hp pz.symm with eq | eq
    · exact out (triple.subset (by simp [eq]))
    · exact out (triple.subset (by simp [eq]))
  · have eq := List.mem_singleton.1 last
    subst z
    have back : TreeRoute G K (v :: (mid.reverse ++ [u])) := by simpa using legs.route.reverse
    have side := back.leaf_neighbour_mem legs.right hp pz.symm
    have reversed : p ∈ (u :: (mid ++ [v])).reverse := by simpa using side
    exact False.elim (out (List.mem_reverse.1 reversed))

/-- No arm visible from the selected legs can touch the retained vertex. -/
theorem TreeLegs.retained_no_arm {n : ℕ} (legs : TreeLegs G K u v mid (some (b,p)))
    (ctx : TreeContext G K) (failure : CoreFailure n G) (theoremS : Stmt.ObstructionTheorem)
    (ends : ShortAfterErase) (girth : Girth5 G) {a : ℕ}
    (arm : a ∈ legArms G K (u :: (mid ++ [v]))) : ¬ Nb G p a := by
  intro pa
  obtain ⟨inside,hp,out,bp,br,claw,_⟩ := legs.shape
  have hb := legs.route.inside b (by simp [inside])
  obtain ⟨ha,z,hz,az⟩ := mem_legArms.1 arm
  have hzK := legs.route.inside _ hz
  have pz : p ≠ z := fun e => out (e ▸ hz)
  have mixed := (failure.double_arm theoremS ends girth ctx.tree ha hp hzK pz pa.symm az).1
  have many := Finset.one_lt_card.2 ⟨b,hb,p,hp,ctx.oriented.ne_of_nb bp⟩
  have four := claw (ctx.leaf_of_mixed many hp mixed)
  have zb : z ≠ b := fun e => ha (br.neighbour_mem (e ▸ az.symm))
  have bz := br.claw_neighbour ctx hb hzK four zb
  exact girth.four b p a z (fun e => ha (e ▸ hb)) pz bp pa az bz.symm

/-- The two edges remaining at the retained vertex have the same direction
and both of their other endpoints survive the full reduction. -/
theorem TreeLegs.retained_ports {n : ℕ} (legs : TreeLegs G K u v mid (some (b,p)))
    (ctx : TreeContext G K) (failure : CoreFailure n G) (theoremS : Stmt.ObstructionTheorem)
    (ends : ShortAfterErase) (girth : Girth5 G) :
    ∃ q r s, Star G p b q r ∧ SArc G s p q ∧ SArc G s p r ∧
      q ∉ u :: (mid ++ [v]) ∧ r ∉ u :: (mid ++ [v]) ∧
      q ∉ legArms G K (u :: (mid ++ [v])) ∧ r ∉ legArms G K (u :: (mid ++ [v])) := by
  obtain ⟨inside,hp,_,bp,_,_,_⟩ := legs.shape
  have hb := legs.route.inside b (by simp [inside])
  obtain ⟨q,r,star⟩ := exists_star₁ ctx.oriented (ctx.cubic p bp.right_mem) bp.symm
  obtain ⟨s,sq,sr⟩ := star.blocks_iff.1 (ctx.induced hp hb bp.symm).1
  exact ⟨q,r,s,star,sq,sr,fun h => star.ab (legs.retained_only ctx h star.nb₂).symm,
    fun h => star.ac (legs.retained_only ctx h star.nb₃).symm,
    fun h => legs.retained_no_arm ctx failure theoremS ends girth h star.nb₂,
    fun h => legs.retained_no_arm ctx failure theoremS ends girth h star.nb₃⟩

end Seven
