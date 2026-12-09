module

public import Draft.Core.ClosedComponent

@[expose] public section

/-!
# Adjacent arms of a closed tree

A run follows the middle arc between two arms. Smoothness at the two
sites fixes the directions of the outer edges. In the absence of a
good-oriented run, adjacent arms form isolated pairs.
-/

namespace Seven

variable {G : Finset (ℕ × ℕ)} {K : Finset ℕ} {u a b v : ℕ}

/-- Two adjacent arms at specified sites, indexed in the direction of their middle arc. -/
structure ArmRun (G : Finset (ℕ × ℕ)) (K : Finset ℕ) (u a b v : ℕ) : Prop where
  leftIn : u ∈ K
  rightIn : v ∈ K
  leftOut : a ∉ K
  rightOut : b ∉ K
  left : Nb G a u
  middle : (a, b) ∈ G
  right : Nb G b v

/-- The conclusion of Lemma 10.3. -/
def NoGoodRun (G : Finset (ℕ × ℕ)) (K : Finset ℕ) : Prop :=
  ∀ ⦃u a b v⦄, ArmRun G K u a b v → (u, a) ∉ G ∧ (b, v) ∉ G

namespace ArmRun

theorem leftArm (run : ArmRun G K u a b v) : OuterAt G K a :=
  ⟨run.leftOut, u, run.leftIn, run.left⟩

theorem rightArm (run : ArmRun G K u a b v) : OuterAt G K b :=
  ⟨run.rightOut, v, run.rightIn, run.right⟩

theorem different_sites (run : ArmRun G K u a b v) (girth : Girth5 G) : u ≠ v := by
  rintro rfl
  exact girth.three u a b run.left.symm (Or.inl run.middle) run.right.symm

theorem site_directions (run : ArmRun G K u a b v) (clean : NoGoodRun G K) :
    (a, u) ∈ G ∧ (v, b) ∈ G :=
  ⟨run.left.resolve_right (clean run).1, run.right.resolve_left (clean run).2⟩

/-- The outer ends of a run complete a directed path on four vertices.
They are distinct and nonadjacent even before Lemma 10.3 is used. -/
theorem ends (run : ArmRun G K u a b v) (o : Oriented G)
    (cubic : ∀ i ∈ supp G, deg G i = 3) (tree : ClosedBlockingTree G K) (girth : Girth5 G) :
    ∃ q r, Star G a u b q ∧ Star G b v a r ∧ (q, a) ∈ G ∧ (b, r) ∈ G ∧ q ≠ r ∧ ¬ Nb G q r := by
  have ab : Nb G a b := Or.inl run.middle
  obtain ⟨q, sa⟩ := exists_star₂ o (cubic a ab.left_mem) run.left ab
    (fun eq => run.rightOut (eq ▸ run.leftIn))
  obtain ⟨r, sb⟩ := exists_star₂ o (cubic b ab.right_mem) run.right ab.symm
    (fun eq => run.leftOut (eq ▸ run.rightIn))
  obtain ⟨s, same, other⟩ := (sa.not_blocks_iff o).1 (tree.exterior_smooth run.leftOut run.leftIn)
  obtain rfl : s = true := same.unique o (sarc_true.2 run.middle)
  obtain ⟨t, rev, exit⟩ := (sb.not_blocks_iff o).1 (tree.exterior_smooth run.rightOut run.rightIn)
  obtain rfl : t = false := rev.unique o (sarc_false.2 run.middle)
  refine ⟨q, r, sa, sb, by simpa using other, by simpa using exit, ?_, ?_⟩
  · rintro rfl
    exact girth.three q a b sa.nb₃.symm ab sb.nb₃.symm
  · exact girth.four q a b r sa.bc.symm sb.bc sa.nb₃.symm ab sb.nb₃ ∘ Nb.symm

end ArmRun

namespace NoGoodRun

/-- At an arm touching another arm, the two directions from the first arm to
the second and to each of its own sites agree. -/
theorem sign_to_site (clean : NoGoodRun G K) {s : Bool} (ha : a ∉ K) (hu : u ∈ K)
    (au : Nb G a u) (hb : OuterAt G K b) (ab : SArc G s a b) : SArc G s a u := by
  obtain ⟨v, hv, bv⟩ := hb.2
  cases s with
  | true =>
    have run : ArmRun G K u a b v := ⟨hu, hv, ha, hb.1, au, sarc_true.1 ab, bv⟩
    exact sarc_true.2 (run.site_directions clean).1
  | false =>
    have run : ArmRun G K v b a u := ⟨hv, hu, hb.1, ha, bv, sarc_false.1 ab, au⟩
    exact sarc_false.2 (run.site_directions clean).2

/-- The arms induce a matching. -/
theorem unique_neighbour (clean : NoGoodRun G K) (o : Oriented G) (d : Subcubic G)
    (tree : ClosedBlockingTree G K) {c : ℕ} (ha : OuterAt G K a) (hb : OuterAt G K b)
    (hc : OuterAt G K c) (ab : Nb G a b) (ac : Nb G a c) : b = c := by
  by_contra bc
  obtain ⟨u, hu, au⟩ := ha.2
  have star : Star G a u b c := star_of_three o (d a) (fun eq => hb.1 (eq ▸ hu))
    (fun eq => hc.1 (eq ▸ hu)) bc au ab ac
  obtain ⟨s, sb⟩ := nb_iff_sarc.1 ab
  obtain ⟨t, tc⟩ := nb_iff_sarc.1 ac
  have eq := (clean.sign_to_site ha.1 hu au hb sb).unique o (clean.sign_to_site ha.1 hu au hc tc)
  exact (tree.exterior_smooth ha.1 hu) (star.blocks_iff.2 ⟨s, sb, eq ▸ tc⟩)

/-- A double arm has no adjacent arm. -/
theorem double_isolated (clean : NoGoodRun G K) (o : Oriented G) (d : Subcubic G)
    (tree : ClosedBlockingTree G K) (ha : a ∉ K) (hu : u ∈ K) (hv : v ∈ K) (uv : u ≠ v)
    (au : Nb G a u) (av : Nb G a v) (hb : OuterAt G K b) : ¬ Nb G a b := by
  intro ab
  have star : Star G a u v b := star_of_three o (d a) uv (fun eq => hb.1 (eq ▸ hu))
    (fun eq => hb.1 (eq ▸ hv)) au av ab
  obtain ⟨s, sb⟩ := nb_iff_sarc.1 ab
  have same := clean.sign_to_site ha hv av hb sb
  exact (tree.exterior_smooth ha hu) (star.blocks_iff.2 ⟨s, same, sb⟩)

end NoGoodRun

/-- The two ends of a run are outside the tree and its entire set of arms. -/
theorem ArmRun.outside_ends (run : ArmRun G K u a b v) (clean : NoGoodRun G K)
    (o : Oriented G) (d : Subcubic G) (tree : ClosedBlockingTree G K) {q r : ℕ}
    (sa : Star G a u b q) (sb : Star G b v a r) :
    q ∉ K ∧ ¬ OuterAt G K q ∧ r ∉ K ∧ ¬ OuterAt G K r := by
  have ab : Nb G a b := Or.inl run.middle
  exact ⟨fun hq => clean.double_isolated o d tree run.leftOut run.leftIn hq sa.ac run.left sa.nb₃
      run.rightArm ab,
    fun hq => sa.bc (clean.unique_neighbour o d tree run.leftArm run.rightArm hq ab sa.nb₃),
    fun hr => clean.double_isolated o d tree run.rightOut run.rightIn hr sb.ac run.right sb.nb₃
      run.leftArm ab.symm,
    fun hr => sb.bc (clean.unique_neighbour o d tree run.rightArm run.leftArm hr ab.symm sb.nb₃)⟩

end Seven
