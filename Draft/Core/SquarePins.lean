module

public import Draft.Core.CapSpine
public import Draft.Core.CapEffective

@[expose] public section

/-! # An intervening square contributes an additional effective pin

Each square vertex uses two slots on the square and the third outside.
An adjacent pair can thus have at most one common neighbour. If none of
its edges carried a replacement, the original graph would contain the
same four-cycle.
-/

namespace Seven.SquareChain

open Finset

variable {G C Q : ArcPin.ArcSet} {K X : Finset ℕ} {F : MoveFamily G K X}

private theorem four_edges (s : Bool) (a b x y : ℕ) :
    ∀ u ∈ ({a,b} : Finset ℕ), ∀ v ∈ ({x,y} : Finset ℕ), Nb (Seven.square s a b x y) u v := by
  intro u hu v hv
  simp only [mem_insert,mem_singleton] at hu hv
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> cases s <;> simp [Seven.square,Nb]

theorem OpenSquare.unaligned (opened : OpenSquare C Q) (sub : Q ⊆ C) (o : Oriented C) (d : Subcubic C) :
    ∀ e ∈ Q, ¬DoubleAligned C e.1 e.2 := by
  obtain ⟨s,a,b,x,y,rfl,nd,out⟩ := opened
  have names := nd
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,List.nodup_nil,not_or,and_true] at names
  let L : Finset ℕ := {a,b}
  let R : Finset ℕ := {x,y}
  have neighbours := four_edges s a b x y
  have away {z t : ℕ} (inside : z ∈ supp (Seven.square s a b x y))
      (outside : t ∉ supp (Seven.square s a b x y)) : z ≠ t :=
    fun eq => outside (eq ▸ inside)
  have only (u : ℕ) (hu : u ∈ L) (v : ℕ) (hv : v ∈ R) : ¬DoubleAligned C u v := by
    obtain ⟨p,remoteP,pu⟩ := out u ((neighbours u hu x (by simp)).left_mem)
    obtain ⟨q,remoteQ,qv⟩ := out v ((neighbours a (by simp) v hv).right_mem)
    have xp := (neighbours u hu x (by simp)).right_mem
    have yp := (neighbours u hu y (by simp)).right_mem
    have aq := (neighbours a (by simp) v hv).left_mem
    have bq := (neighbours b (by simp) v hv).left_mem
    have left := star_of_three o (d u) (show x≠y by grind) (away xp remoteP) (away yp remoteP)
      ((neighbours u hu x (by simp)).mono sub) ((neighbours u hu y (by simp)).mono sub) pu
    have right := star_of_three o (d v) (show a≠b by grind) (away aq remoteQ) (away bq remoteQ)
      ((neighbours a (by simp) v hv).symm.mono sub) ((neighbours b (by simp) v hv).symm.mono sub) qv
    have common {z : ℕ} (az : Aligned C u v z) : z=p := by
      have near := az.elim (fun h => And.intro (Nb.of_mem h.1) (Nb.of_mem h.2))
        (fun h => And.intro (Nb.of_mem' h.1) (Nb.of_mem' h.2))
      have l := (left.nb z).1 near.1
      have r := (right.nb z).1 near.2
      have xq := away xp remoteQ
      have yq := away yp remoteQ
      grind
    rintro ⟨z,w,ne,first,last⟩
    exact ne ((common first).trans (common last).symm)
  intro e he
  have bip : (e.1 ∈ L ∧ e.2 ∈ R) ∨ (e.2 ∈ L ∧ e.1 ∈ R) := by
    rcases e with ⟨i,j⟩
    cases s <;> simp [Seven.square,L,R] at he ⊢ <;> grind
  exact bip.elim (fun h => only _ h.1 _ h.2) (fun h bad => only _ h.1 _ h.2 bad.symm)

theorem OpenSquare.pin (open' : OpenSquare C Q) (sub : Q ⊆ C) (shore : C ⊆ F.graph)
    (legal : Oriented F.graph) (d : Subcubic C) (girth : Girth5 G) (keep : LegMove → Bool)
    (test : F.PinTest keep C Q) : (F.effectiveOn keep C Q).Nonempty := by
  classical
  by_contra none
  have clear := open'.unaligned sub (legal.mono shore) d
  have actual : Q ⊆ G := by
    intro e he
    rcases mem_union.1 (shore (sub he)) with old | moved
    · exact del_subset old
    · obtain ⟨m,hm,rfl⟩ := mem_image.1 moved
      exact False.elim (none ⟨m,mem_filter.2 ⟨hm,he,test _ hm he (fun _ => clear _ he)⟩⟩)
  obtain ⟨s,a,b,x,y,rfl,nd,_⟩ := open'
  have k := four_edges s a b x y
  have clean := girth.mono actual
  have names := nd
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,List.nodup_nil,not_or,and_true] at names
  exact clean.four a x b y (by grind) (by grind) (k _ (by simp) _ (by simp)) (k _ (by simp) _ (by simp)).symm
    (k _ (by simp) _ (by simp)) (k _ (by simp) _ (by simp)).symm

end Seven.SquareChain
