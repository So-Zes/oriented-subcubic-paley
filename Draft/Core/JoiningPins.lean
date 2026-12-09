module

public import Draft.Core.ChainPinCounts

@[expose] public section

/-!
# The joining arcs of two exposed end pieces

Both terminals use their third incidence for the joining arc. Their two
other neighbours lie in disjoint cap supports. Thus these arcs also pass
the effectiveness test whenever they carry a replacement.
-/

namespace Seven.SquareChain

open Finset ChainEnds

variable {G C L R : ArcPin.ArcSet} {K X : Finset ℕ} {F : MoveFamily G K X}
    {a b x y : ℕ} {s : Bool}

private theorem joining_edges (s : Bool) (a b x y : ℕ) :
    Nb (links s a b x y) a x ∧ Nb (links s a b x y) b y := by cases s <;> simp [links,Nb]

private theorem joining_pairs {e : ℕ × ℕ} (h : e ∈ links s a b x y) : Endpoints e a x ∨ Endpoints e b y := by
  cases s <;> simp only [links,Bool.false_eq_true,ite_false,ite_true,mem_insert,mem_singleton] at h
  all_goals rcases h with rfl | rfl <;> simp [Endpoints]

theorem join_outside (left : EndPiece L a b) (right : EndPiece R x y) (sep : Disjoint (supp L) (supp R))
    {e : ℕ × ℕ} (h : e ∈ links s a b x y) : e ∉ L ∧ e ∉ R := by
  have l := (Arm.cap left).sites
  have r := (Arm.cap right).sites
  rcases joining_pairs h with (rfl | rfl) | (rfl | rfl)
  all_goals
    constructor
    · intro inside
      first | exact disjoint_left.1 sep (snd_mem_supp inside) r.1 | exact disjoint_left.1 sep (fst_mem_supp inside) r.1
            | exact disjoint_left.1 sep (snd_mem_supp inside) r.2 | exact disjoint_left.1 sep (fst_mem_supp inside) r.2
    · intro inside
      first | exact disjoint_left.1 sep l.1 (fst_mem_supp inside) | exact disjoint_left.1 sep l.1 (snd_mem_supp inside)
            | exact disjoint_left.1 sep l.2 (fst_mem_supp inside) | exact disjoint_left.1 sep l.2 (snd_mem_supp inside)

theorem join_clear (left : EndPiece L a b) (right : EndPiece R x y) (sep : Disjoint (supp L) (supp R))
    (o : Oriented C) (d : Subcubic C) (lC : L ⊆ C) (rC : R ⊆ C) (jC : links s a b x y ⊆ C)
    {e : ℕ × ℕ} (h : e ∈ links s a b x y) : ¬DoubleAligned C e.1 e.2 := by
  obtain ⟨E,la,lb⟩ := Seven.EndPiece.cap_frame left
  obtain ⟨T,rx,ry⟩ := Seven.EndPiece.cap_frame right
  obtain ⟨ax,by'⟩ := joining_edges s a b x y
  have one {u v p q i j : ℕ} (up : Nb L u p) (uq : Nb L u q) (vi : Nb R v i) (vj : Nb R v j)
      (pq : p≠q) (ij : i≠j) (uv : Nb C u v) : ¬DoubleAligned C u v := by
    have away {z w : ℕ} (zL : z ∈ supp L) (wR : w ∈ supp R) : z≠w := fun eq => disjoint_left.1 sep (eq ▸ zL) wR
    have su := star_of_three o (d _) pq (away up.right_mem vi.left_mem) (away uq.right_mem vi.left_mem)
      (up.mono lC) (uq.mono lC) uv
    have sv := star_of_three o (d _) ij (away up.left_mem vi.right_mem).symm (away up.left_mem vj.right_mem).symm
      (vi.mono rC) (vj.mono rC) uv.symm
    rintro ⟨z,_,_,mixed,_⟩
    have both := mixed.elim (fun h => And.intro (Nb.of_mem h.1) (Nb.of_mem h.2))
      (fun h => And.intro (Nb.of_mem' h.1) (Nb.of_mem' h.2))
    have zl := (su.nb z).1 both.1
    have zr := (sv.nb z).1 both.2
    have ui := o.ne_of_nb both.1
    have vj' := o.ne_of_nb both.2
    have inL : z ∈ supp L := by
      rcases zl with e | e | e
      · exact e.symm ▸ up.right_mem
      · exact e.symm ▸ uq.right_mem
      · exact False.elim (vj' e.symm)
    have inR : z ∈ supp R := by
      rcases zr with e | e | e
      · exact e.symm ▸ vi.right_mem
      · exact e.symm ▸ vj.right_mem
      · exact False.elim (ui e.symm)
    exact disjoint_left.1 sep inL inR
  have lne : E.x≠E.y := fun eq => (List.nodup_cons.1 E.names).1 (by simp [eq])
  have rne : T.x≠T.y := fun eq => (List.nodup_cons.1 T.names).1 (by simp [eq])
  have first := one (la ▸ E.xa.symm) (la ▸ E.ay) (rx ▸ T.xa.symm) (rx ▸ T.ay) lne rne (ax.mono jC)
  have last := one (lb ▸ E.xb.symm) (lb ▸ E.by_) (ry ▸ T.xb.symm) (ry ▸ T.by_) lne rne (by'.mono jC)
  rcases joining_pairs h with (rfl | rfl) | (rfl | rfl)
  exacts [first,fun bad => first bad.symm,last,fun bad => last bad.symm]

end Seven.SquareChain
