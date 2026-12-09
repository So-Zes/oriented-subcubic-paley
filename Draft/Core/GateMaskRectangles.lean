module

public import Draft.Core.GateJointCover
public import Draft.Core.GateHubCache
public import Draft.Core.GateStarPlaneRead
public import Draft.Core.GateStarPaintable

@[expose] public section

/-!
# Intersecting the two exterior masks before taking their product

In a biclique gate the three private vertices meet the same three hubs.
For one list of hubs, intersect the allowed inputs at each of the first two
vertices, and take the union of the allowed inputs at the third vertex.
When the latter union is full, the product of the first two intersections
is a rectangle of pairs that extend for every third input.
-/

namespace Seven.GateStar.Masks

structure Dimensions where
  first : Nat
  second : Nat
  third : Nat

structure Tables where
  first : Nat → Nat
  second : Nat → Nat
  third : Nat → Nat

def Tables.stored (first second third : HubTable) : Tables :=
  ⟨first.entry, second.entry, third.entry⟩

def common (table : Nat → Nat) (top : Nat) (hs : List Nat) : Nat :=
  hs.foldr (fun h tail => Nat.land (table h) tail) top

def rectangle (D : Dimensions) (T : Tables) (w : Nat) : Nat :=
  let hs := Joint.unpack w
  let third := hs.foldr (fun h tail => Nat.lor tail (T.third h)) 0
  if hs.all (fun h => decide (h < 343)) && (third == Joint.mask D.third) then
    Joint.grid D.first D.second
      (common T.first (Joint.mask D.first) hs) (common T.second (Joint.mask D.second) hs)
  else 0

/-- The third input is free at every pair in the specified area. -/
def Claim (D : Dimensions) (T : Tables) (area : Nat) : Prop :=
  ∀ {x y z}, x < D.first → y < D.second → z < D.third →
    area.testBit (x * D.second + y) = true →
    ∃ h < 343, (T.first h).testBit x = true ∧
      (T.second h).testBit y = true ∧ (T.third h).testBit z = true

private theorem common_mem {t : Nat → Nat} {top i h : Nat} {hs : List Nat}
    (bits : (common t top hs).testBit i = true) (mem : h ∈ hs) :
    (t h).testBit i = true := by
  induction hs with
  | nil => cases mem
  | cons k ks ih =>
    change (t k &&& common t top ks).testBit i = true at bits
    obtain ⟨here, tail⟩ := Bool.and_eq_true_iff.1 ((Nat.testBit_and ..) ▸ bits)
    rcases List.mem_cons.1 mem with rfl | there
    · exact here
    · exact ih tail there

theorem rectangle_claim (D : Dimensions) (T : Tables) (w : Nat) :
    Claim D T (rectangle D T w) := by
  intro x y z hx hy hz bit
  dsimp only [rectangle] at bit
  split at bit
  next ok =>
    obtain ⟨bounds, covers⟩ := Bool.and_eq_true_iff.1 ok
    have third : (Joint.mask D.third).testBit z = true := by
      rw [Joint.mask, Nat.testBit_two_pow_sub_one]
      exact decide_eq_true hz
    obtain ⟨h, inside, last⟩ :=
      (fold_witness (Joint.unpack w) T.third z).1 ((beq_iff_eq.1 covers).symm ▸ third)
    rw [Joint.grid_bit _ _ hx hy] at bit
    obtain ⟨left, right⟩ := Bool.and_eq_true_iff.1 bit
    exact ⟨h, of_decide_eq_true (List.all_eq_true.1 bounds h inside),
      common_mem left inside, common_mem right inside, last⟩
  next => simp at bit

theorem Claim.join {D T a b} (left : Claim D T a) (right : Claim D T b) :
    Claim D T (a ||| b) := by
  intro x y z hx hy hz bit
  rcases Bool.or_eq_true_iff.1 ((Nat.testBit_or ..) ▸ bit) with l | r
  · exact left hx hy hz l
  · exact right hx hy hz r

/-- Each block of packed hub lists can be checked independently. -/
theorem packed {D T area} (words : List Nat)
    (ok : words.foldr (fun w tail => tail ||| rectangle D T w) 0 = area) :
    Claim D T area := by
  intro x y z hx hy hz bit
  obtain ⟨w, _, hit⟩ := (fold_witness words (rectangle D T) _).1 (ok.symm ▸ bit)
  exact rectangle_claim D T w hx hy hz hit

theorem read {a b c : Shape} {pa pb pc : Projection} {T : Tables}
    (left : pa.Matches a true) (mid : pb.Matches b false) (right : pc.Matches c false)
    (first : ∀ h < 343, T.first h = pa.view h) (second : ∀ h < 343, T.second h = pb.view h)
    (third : ∀ h < 343, T.third h = pc.view h)
    (covered : let m := Slice.size (a.bases true)
               let n := Slice.size (b.bases false)
               let q := Slice.size (c.bases false)
               Claim ⟨m,n,q⟩ T (Joint.mask (m*n))) : AllLabels a b c := by
  intro x y z hx hy hz
  have bound := Nat.mul_le_mul_right (Slice.size (b.bases false)) hx
  rw [Nat.succ_mul] at bound
  have bit : (Joint.mask (Slice.size (a.bases true) * Slice.size (b.bases false))).testBit
      (x * Slice.size (b.bases false) + y) = true := by
    rw [Joint.mask, Nat.testBit_two_pow_sub_one]
    exact decide_eq_true (by omega)
  obtain ⟨h, small, one, two, three⟩ := covered hx hy hz bit
  rw [first h small] at one
  rw [second h small] at two
  rw [third h small] at three
  exact ⟨h, small, pa.read left small hx one, pb.read mid small hy two, pc.read right small hz three⟩

theorem labels {a b c : Shape} {pa pb pc : Projection} {ha hb hc : HubTable}
    (left : pa.Matches a true) (mid : pb.Matches b false) (right : pc.Matches c false)
    (first : ha.Span pa 0 343) (second : hb.Span pb 0 343) (third : hc.Span pc 0 343)
    (covered : let m := Slice.size (a.bases true)
               let n := Slice.size (b.bases false)
               let q := Slice.size (c.bases false)
               Claim ⟨m,n,q⟩ (Tables.stored ha hb hc) (Joint.mask (m*n))) : AllLabels a b c :=
  read (T := Tables.stored ha hb hc) left mid right (fun h b => first h (Nat.zero_le _) b)
    (fun h b => second h (Nat.zero_le _) b) (fun h b => third h (Nat.zero_le _) b) covered

theorem direct {a b c : Shape} {pa pb pc : Projection}
    (left : pa.Matches a true) (mid : pb.Matches b false) (right : pc.Matches c false)
    (covered : let m := Slice.size (a.bases true)
               let n := Slice.size (b.bases false)
               let q := Slice.size (c.bases false)
               Claim ⟨m,n,q⟩ ⟨pa.view,pb.view,pc.view⟩ (Joint.mask (m*n))) : AllLabels a b c :=
  read (T := ⟨pa.view,pb.view,pc.view⟩) left mid right
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) covered

end Seven.GateStar.Masks
