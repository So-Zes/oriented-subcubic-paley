module

public import Draft.Core.CapJoinRows

@[expose] public section

/-! # Overlaying two physical cap restorations

The right-hand cap sees unchanged colours at all of its sites when the
left-hand restoration is overlaid. Both ends continue to see the
original palette at every exterior arm contact.
-/

namespace Seven

open Finset EndGate

namespace CapPlacement

variable {G E : ArcPin.ArcSet} {K X : Finset ℕ} (F : MoveFamily G K X) {a b : ℕ} (T : CapPlacement E a b)

theorem restore (f : ℕ → Label) {x y z : Label} (ok : End (kind T.long) T.back (T.sig F f) x y z)
    (off : ∀ m ∈ F.moves, m.firstSite ∉ supp E ∧ m.lastSite ∉ supp E) :
    ∃ h : ℕ → Label, h a=x ∧ h b=y ∧ (T.long=true → h (T.name 4)=z) ∧
      (∀ v ∉ supp E, h v=f v) ∧ ∀ e ∈ E, (F.piece e).Fits h := by
  obtain ⟨h,p,q,t,fixed,rel⟩ := Bounded.Cap.restore F T.injective f ok (T.image ▸ off)
  exact ⟨h,T.first ▸ p,T.second ▸ q,t,T.image.symm ▸ fixed,T.image.symm ▸ rel⟩

end CapPlacement

namespace SquareChain.CapJoin

variable {G S : ArcPin.ArcSet} {K X : Finset ℕ} (F : MoveFamily G K X) (J : CapJoin S)

structure Colours (f : ℕ → Label) (a b z x y t : Label) where
  c : ℕ → Label
  first : c J.a=a
  second : c J.b=b
  third : c J.x=x
  fourth : c J.y=y
  left_tip : J.left.long=true → c (J.left.name 4)=z
  right_tip : J.right.long=true → c (J.right.name 4)=t
  exterior : ∀ v ∉ supp S, c v=f v
  interior : ∀ e ∈ J.L ∪ J.R, (F.piece e).Fits c

theorem overlay (f : ℕ → Label) {a b z x y t : Label}
    (left : End (kind J.left.long) J.left.back (J.left.sig F f) a b z)
    (right : End (kind J.right.long) J.right.back (J.right.sig F f) x y t)
    (off : ∀ m ∈ F.moves, m.firstSite ∉ supp S ∧ m.lastSite ∉ supp S) :
    Nonempty (J.Colours F f a b z x y t) := by
  have exterior {A : ArcPin.ArcSet} (sub : A ⊆ S) (m : LegMove) (hm : m ∈ F.moves) :
      m.firstSite ∉ supp A ∧ m.lastSite ∉ supp A := by
    obtain ⟨p,q⟩ := off m hm
    exact ⟨fun h => p (supp_mono sub h),fun h => q (supp_mono sub h)⟩
  obtain ⟨l,la,lb,lz,lf,le⟩ := J.left.restore F f left (exterior J.left_sub)
  obtain ⟨r,rx,ry,rt,rf,re⟩ := J.right.restore F f right (exterior J.right_sub)
  let c (v : ℕ) := if v ∈ supp J.L then l v else r v
  have onL {v : ℕ} (h : v ∈ supp J.L) : c v=l v := ite_eq_left h
  have onR {v : ℕ} (h : v ∈ supp J.R) : c v=r v := ite_eq_right (disjoint_right.1 J.disjoint h)
  have keep {v : ℕ} (h : v ∉ supp S) : c v=f v := by
    have cleanL : v ∉ supp J.L := fun hv => h (supp_mono J.left_sub hv)
    have cleanR : v ∉ supp J.R := fun hv => h (supp_mono J.right_sub hv)
    exact (ite_eq_right cleanL).trans (rf v cleanR)
  refine ⟨c,(onL J.left.ports.1).trans la,(onL J.left.ports.2).trans lb,
    (onR J.right.ports.1).trans rx,(onR J.right.ports.2).trans ry,fun h => (onL (J.left.tip_mem h)).trans (lz h),
    fun h => (onR (J.right.tip_mem h)).trans (rt h),fun _ h => keep h,?_⟩
  intro e he
  apply (F.fits_piece (f:=f) (fun m hm => ⟨keep (off m hm).1,keep (off m hm).2⟩) e).1
  rcases mem_union.1 he with hl | hr
  · rw [onL (fst_mem_supp hl),onL (snd_mem_supp hl)]
    exact (F.fits_piece (f:=f) (fun m hm => ⟨lf _ (exterior J.left_sub m hm).1,lf _ (exterior J.left_sub m hm).2⟩) e).2 (le _ hl)
  · rw [onR (fst_mem_supp hr),onR (snd_mem_supp hr)]
    exact (F.fits_piece (f:=f) (fun m hm => ⟨rf _ (exterior J.right_sub m hm).1,rf _ (exterior J.right_sub m hm).2⟩) e).2 (re _ hr)

theorem Colours.joined {f : ℕ → Label} {a b z x y t : Label} (P : J.Colours F f a b z x y t) (shape : J.Labelled F)
    (one : incident J.dir a x) (two : incident J.dir y b) : ∀ e ∈ S, (F.piece e).Fits P.c := by
  intro e he
  rw [J.edges,mem_union] at he
  rcases he with inside | join
  · exact P.interior e inside
  · rw [MoveFamily.piece,shape.clear e join]
    cases sign : J.dir <;> simp only [links,sign,Bool.false_eq_true,ite_false,ite_true,mem_insert,mem_singleton] at join
    all_goals
      rcases join with rfl | rfl <;> simp only [GatePiece.Fits,P.first,P.second,P.third,P.fourth]
      all_goals first | exact (by simpa [incident,sign] using one) | exact (by simpa [incident,sign] using two)

end SquareChain.CapJoin
end Seven
