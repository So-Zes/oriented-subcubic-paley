module

public import Draft.Parts.Arcs.ObsTransport

@[expose] public section

/-!
# The two ends of a chain

An end piece is a diamond or an alternating square with its remote pair
closed. Any equality-forcing half contains one such piece. A longer chain
contains two vertex-disjoint end pieces. This decomposition is used for the
two-arc requests in §6 and the mark counts in §§9 and 13.
-/

namespace Seven
namespace ChainEnds

variable {V : Type*} [DecidableEq V]

/-- A single directed arc or a two-arc path in either direction. -/
def Closing (A : Finset (V × V)) (x y : V) : Prop :=
  A = {(x,y)} ∨ A = {(y,x)} ∨ ∃ z, z ≠ x ∧ z ≠ y ∧ (A = {(x,z),(z,y)} ∨ A = {(y,z),(z,x)})

theorem Closing.swap {A : Finset (V × V)} {x y : V} (h : Closing A x y) : Closing A y x := by
  rcases h with h | h | ⟨z,zx,zy,p⟩
  · exact Or.inr (Or.inl h)
  · exact Or.inl h
  · exact Or.inr (Or.inr ⟨z,zy,zx,p.symm⟩)

theorem square_sites {s : Bool} {a b x y v : V} :
    v ∈ supp (Seven.square s a b x y) ↔ v = a ∨ v = b ∨ v = x ∨ v = y := by
  cases s <;> simp [Seven.square, supp_insert, supp_singleton] <;> tauto

inductive EndPiece : Finset (V × V) → V → V → Prop
  | diamond {x y s t : V} (h : [x,y,s,t].Nodup) :
      EndPiece {(s,x), (s,y), (x,t), (y,t), (s,t)} x y
  | square (dir : Bool) {C : Finset (V × V)} {a b x y : V} (cl : Closing C a b)
      (ab : a ≠ b) (xy : x ≠ y) (ax : x ∉ supp C) (ay : y ∉ supp C)
      (ha : a ∈ supp C) (hb : b ∈ supp C) :
      EndPiece (C ∪ Seven.square dir a b x y) x y

def HasPiece (A : Finset (V × V)) : Prop :=
  ∃ E ⊆ A, ∃ x y, EndPiece E x y

def Away (A : Finset (V × V)) (x y : V) : Prop :=
  ∃ E ⊆ A, x ∉ supp E ∧ y ∉ supp E ∧ ∃ p q, EndPiece E p q

/-- A half ends at a short closure or already contains a whole end piece
strictly away from its attachment vertices. -/
theorem force_pieces {k : Bool} {A : Finset (V × V)} {x y : V} (f : Forces k A x y) :
    (k = true → HasPiece A) ∧ (k = false → Closing A x y ∨ Away A x y) := by
  induction f with
  | alpha _ => exact ⟨fun e => (Bool.false_ne_true e).elim, fun _ => Or.inl (Or.inl rfl)⟩
  | @beta x y z d =>
    have zx : z ≠ x := fun k => by simp [k] at d
    have zy : z ≠ y := fun k => by simp [k] at d
    exact ⟨fun e => (Bool.false_ne_true e).elim,
      fun _ => Or.inl (Or.inr (Or.inr ⟨z, zx, zy, Or.inl rfl⟩))⟩
  | @gamma x y s t distinct =>
    exact ⟨fun _ => ⟨_, Finset.Subset.rfl, x, y, .diamond distinct⟩,
      fun e => (Bool.false_ne_true e.symm).elim⟩
  | @square s A a b x y child hx hy xy ih =>
    refine ⟨fun _ => ?_, fun e => (Bool.false_ne_true e.symm).elim⟩
    rcases ih.2 rfl with cl | ⟨E, sub, _, _, p, q, cap⟩
    · exact ⟨_, Finset.Subset.rfl, x, y,
        .square s cl child.ne xy hx hy child.left_mem child.right_mem⟩
    · exact ⟨E, sub.trans Finset.subset_union_left, p, q, cap⟩
  | @join A a b x y child hx hy _ ih =>
    obtain ⟨E, sub, p, q, cap⟩ := ih.1 rfl
    exact ⟨fun e => (Bool.false_ne_true e).elim, fun _ => Or.inr
      ⟨E, sub.trans Finset.subset_union_left, fun m => hx (supp_mono sub m),
        fun m => hy (supp_mono sub m), p, q, cap⟩⟩
  | swap _ ih =>
    exact ⟨ih.1, fun h => (ih.2 h).imp Closing.swap
      fun ⟨E, sub, a, b, cap⟩ => ⟨E, sub, b, a, cap⟩⟩

/-- One end piece and its other closing form the entire chain. -/
def Elementary (S : Finset (V × V)) : Prop :=
  ∃ E C x y, EndPiece E x y ∧ Closing C x y ∧ supp E ∩ supp C = {x,y} ∧ S = E ∪ C

/-- The two witnesses use disjoint vertex sets, even at their free pairs. -/
def TwoPieces (S : Finset (V × V)) : Prop :=
  ∃ E ⊆ S, ∃ F ⊆ S, Disjoint (supp E) (supp F) ∧
    (∃ x y, EndPiece E x y) ∧ ∃ a b, EndPiece F a b

private theorem turn_square (s : Bool) (a b x y : V) :
    Seven.square (!s) x y a b = Seven.square s a b x y := by
  ext ⟨u,v⟩
  cases s <;> simp [Seven.square] <;> tauto

private theorem remote_from_cap {A C : Finset (V × V)} {x y v : V}
    (cut : supp A ∩ supp C = {x,y}) (hv : v ∈ supp A) (vx : v ≠ x) (vy : v ≠ y) :
    v ∉ supp C := by
  intro hc
  have both := Finset.mem_inter.2 ⟨hv, hc⟩
  rw [cut, Finset.mem_insert, Finset.mem_singleton] at both
  exact both.elim vx vy

private theorem terminal_mem {C : Finset (V × V)} {x y : V} (c : Closing C x y) :
    x ∈ supp C ∧ y ∈ supp C := by
  rcases c with rfl | rfl | ⟨z, _, _, rfl | rfl⟩ <;> simp

/-- Close the exposed pair of an equality-forcing half. Turning the final
square around exhibits its near end when the remote half is already long. -/
theorem close_half {k : Bool} {A : Finset (V × V)} {x y : V} (f : Forces k A x y) :
    k = true → ∀ C, Closing C x y → supp A ∩ supp C = {x,y} →
      Elementary (A ∪ C) ∨ TwoPieces (A ∪ C) := by
  induction f with
  | alpha _ | beta _ | join _ _ _ _ _ => exact fun e => (Bool.false_ne_true e).elim
  | @gamma x y s t d =>
    exact fun _ C cl cut => Or.inl ⟨_, C, x, y, .diamond d, cl, cut, rfl⟩
  | swap _ ih =>
    intro eq C cl cut
    exact ih eq C cl.swap (cut.trans (Finset.pair_comm ..))
  | @square s A a b x y f hx hy xy _ =>
    intro _ C cl cut
    rcases (force_pieces f).2 rfl with base | ⟨E, sub, ha, hb, p, q, cap⟩
    · exact Or.inl ⟨_, C, x, y, .square s base f.ne xy hx hy f.left_mem f.right_mem,
        cl, cut, rfl⟩
    · right
      let F := C ∪ Seven.square (!s) x y a b
      have av {v : V} (vA : v ∈ supp A) : v ∉ supp C :=
        remote_from_cap cut (supp_mono Finset.subset_union_left vA)
          (fun eq => hx (eq ▸ vA)) (fun eq => hy (eq ▸ vA))
      have cap' : EndPiece F a b :=
        .square (!s) cl xy f.ne (av f.left_mem) (av f.right_mem) (terminal_mem cl).1 (terminal_mem cl).2
      have rightSub : F ⊆ (A ∪ Seven.square s a b x y) ∪ C := by
        change C ∪ Seven.square (!s) x y a b ⊆ _
        rw [turn_square]
        exact Finset.union_subset Finset.subset_union_right
          (Finset.subset_union_right.trans Finset.subset_union_left)
      refine ⟨E, sub.trans (Finset.subset_union_left.trans Finset.subset_union_left), F,
        rightSub, Finset.disjoint_left.2 ?_, ⟨p, q, cap⟩, a, b, cap'⟩
      intro w wE wF
      have wA := supp_mono sub wE
      change w ∈ supp (C ∪ Seven.square (!s) x y a b) at wF
      rw [supp_union, Finset.mem_union, square_sites] at wF
      rcases wF with old | rfl | rfl | rfl | rfl
      · exact av wA old
      · exact hx wA
      · exact hy wA
      · exact ha wE
      · exact hb wE

theorem chain_decomposition {A B : Finset (V × V)} {x y : V}
    (a : Forces false A x y) (b : Forces true B x y) (cut : supp A ∩ supp B = {x,y}) :
    Elementary (A ∪ B) ∨ TwoPieces (A ∪ B) := by
  rcases (force_pieces a).2 rfl with close | ⟨E, i, hx, hy, p, q, cap⟩
  · rw [Finset.union_comm]
    exact close_half b rfl A close (by rwa [Finset.inter_comm])
  · obtain ⟨F, j, r, t, cap'⟩ := (force_pieces b).1 rfl
    refine Or.inr ⟨E, i.trans Finset.subset_union_left, F, j.trans Finset.subset_union_right,
      Finset.disjoint_left.2 ?_, ⟨p,q,cap⟩, r,t,cap'⟩
    intro w wE wF
    exact remote_from_cap cut (supp_mono i wE) (fun eq => hx (eq ▸ wE))
      (fun eq => hy (eq ▸ wE)) (supp_mono j wF)

end ChainEnds
end Seven
