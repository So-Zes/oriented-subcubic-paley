module

public import Draft.Core.LegArms

@[expose] public section

/-!
# Directed paths at single arms and ordered pairs

The middle arc identifies a paired arm and its partner, independently of
their order along the tree path. A kept partner is permitted by the
single-arm statement, whose forbidden set is the set actually deleted.
-/

namespace Seven

variable {G : Finset (ℕ × ℕ)} {K : Finset ℕ} {nodes : List ℕ} {u a b v : ℕ}

/-- Smoothness towards the site puts the two remaining neighbours in directed order. -/
theorem TreeContext.arm_ports (ctx : TreeContext G K) (hu : u ∈ K) (ha : a ∉ K)
    (au : Nb G a u) : ∃ q r, Star G a u q r ∧ (q,a) ∈ G ∧ (a,r) ∈ G := by
  obtain ⟨p,t,star⟩ := exists_star₁ ctx.oriented (ctx.cubic a au.left_mem) au
  obtain ⟨s,sp,st⟩ := (star.not_blocks_iff ctx.oriented).1 (ctx.tree.exterior_smooth ha hu)
  cases s with
  | false => exact ⟨p,t,star,sarc_false.1 sp,by simpa using st⟩
  | true => exact ⟨t,p,star.swap,by simpa using st,sarc_true.1 sp⟩

/-- A mark for an arm with one visible site has both ports outside all
specified marked arms, including when its other tree incidence stays. -/
theorem TreeRoute.single_ports (route : TreeRoute G K nodes) (ctx : TreeContext G K)
    {marked : Finset ℕ} (site : u ∈ nodes) (exterior : a ∉ K) (arm : Nb G a u)
    (one : ∀ z ∈ nodes, Nb G a z → z = u) (alone : ∀ w ∈ marked, ¬ Nb G a w) :
    ∃ q r, Star G a u q r ∧ (q,a) ∈ G ∧ (a,r) ∈ G ∧
      q ∉ nodes ∧ q ∉ marked ∧ r ∉ nodes ∧ r ∉ marked := by
  obtain ⟨q,r,star,enter,leave⟩ := ctx.arm_ports (route.inside _ site) exterior arm
  exact ⟨q,r,star,enter,leave,fun hq => star.ab (one q hq star.nb₂).symm,
    fun hq => alone q hq star.nb₂, fun hr => star.ac (one r hr star.nb₃).symm,
    fun hr => alone r hr star.nb₃⟩

/-- A physical paired arm has exactly one site in the full tree. -/
theorem ArmRun.only_sites (run : ArmRun G K u a b v) (clean : NoGoodRun G K)
    (o : Oriented G) (d : Subcubic G) (tree : ClosedBlockingTree G K) :
    (∀ x ∈ K, Nb G a x → x = u) ∧ ∀ x ∈ K, Nb G b x → x = v := by
  have ab : Nb G a b := Or.inl run.middle
  constructor
  · intro x hx ax
    by_contra ne
    exact clean.double_isolated o d tree run.leftOut hx run.leftIn ne ax run.left run.rightArm ab
  · intro x hx bx
    by_contra ne
    exact clean.double_isolated o d tree run.rightOut hx run.rightIn ne bx run.right run.leftArm ab.symm

/-- The directed chain at a run, both exact stars, the two site directions
and the surviving endpoints for any subpath of the same tree. -/
theorem ArmRun.route_ports (run : ArmRun G K u a b v) (route : TreeRoute G K nodes)
    (ctx : TreeContext G K) (d : Subcubic G) (clean : NoGoodRun G K) (girth : Girth5 G) :
    ∃ q r, Star G a u b q ∧ Star G b v a r ∧ (q,a) ∈ G ∧ (b,r) ∈ G ∧
      (a,u) ∈ G ∧ (v,b) ∈ G ∧ q ≠ r ∧ ¬ Nb G q r ∧
      q ∉ nodes ∧ q ∉ legArms G K nodes ∧ r ∉ nodes ∧ r ∉ legArms G K nodes := by
  obtain ⟨q,r,left,right,qa,br,ne,far⟩ := run.ends ctx.oriented ctx.cubic ctx.tree girth
  obtain ⟨qout,qn,rout,rn⟩ := run.outside_ends clean ctx.oriented d ctx.tree left right
  obtain ⟨au,vb⟩ := run.site_directions clean
  exact ⟨q,r,left,right,qa,br,au,vb,ne,far,fun h => qout (route.inside _ h),
    fun h => qn (route.outer_of_arm h), fun h => rout (route.inside _ h),
    fun h => rn (route.outer_of_arm h)⟩

end Seven
