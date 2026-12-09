module

public import Draft.Core.CapFrame
public import Draft.Core.PinEffectiveness

@[expose] public section

/-! # Ordinary marks on the spokes of an end are effective

The two free ports of a cap use their remaining incidence outside its
support. Thus a spoke of either colour has at most one common neighbour
at its ends. The closing edge of a diamond is the single possible
exception.
-/

namespace Seven

open ChainEnds

variable {E C : ArcPin.ArcSet}

private theorem no_aligned_of_one {x y v : ℕ} (only : ∀ z, Nb C x z → Nb C y z → z=v) :
    ¬ DoubleAligned C x y := by
  have near {a b z : ℕ} (h : Aligned C a b z) : Nb C a z ∧ Nb C b z :=
    h.elim (fun h => ⟨Nb.of_mem h.1,Nb.of_mem h.2⟩) (fun h => ⟨Nb.of_mem' h.1,Nb.of_mem' h.2⟩)
  rintro ⟨z,w,ne,hz,hw⟩
  exact ne ((only z (near hz).1 (near hz).2).trans (only w (near hw).1 (near hw).2).symm)

namespace CapFrame

variable (F : CapFrame E)

def tail (F : CapFrame E) := if F.long then F.t else F.y

def tail' (F : CapFrame E) := if F.long then F.t else F.x

theorem hubs (sub : E ⊆ C) (o : Oriented C) (d : Subcubic C) :
    Star C F.x F.a F.b F.tail ∧ Star C F.y F.a F.b F.tail' := by
  have names := F.names
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,List.nodup_nil,not_or,and_true] at names
  have last := F.last
  cases flag : F.long with
  | false =>
    simp only [flag,Bool.false_eq_true,ite_false] at last
    exact ⟨star_of_three o (d _) (by grind) (by simp [tail,flag]; grind)
      (by simp [tail,flag]; grind) (F.xa.mono sub) (F.xb.mono sub) (by simpa [tail,flag] using last.mono sub),
      star_of_three o (d _) (by grind) (by simp [tail',flag]; grind) (by simp [tail',flag]; grind)
        (F.ay.symm.mono sub) (F.by_.symm.mono sub) (by simpa [tail',flag] using last.symm.mono sub)⟩
  | true =>
    simp only [flag,ite_true] at last
    exact ⟨star_of_three o (d _) (by grind) (by simp [tail,flag]; grind) (by simp [tail,flag]; grind)
      (F.xa.mono sub) (F.xb.mono sub) (by simpa [tail,flag] using last.1.mono sub),
      star_of_three o (d _) (by grind) (by simp [tail',flag]; grind) (by simp [tail',flag]; grind)
      (F.ay.symm.mono sub) (F.by_.symm.mono sub) (by simpa [tail',flag] using last.2.symm.mono sub)⟩

private theorem hub_neighbours (sub : E ⊆ C) (o : Oriented C) (d : Subcubic C) :
    (∀ z, Nb C F.x z → z ∈ supp E) ∧ (∀ z, Nb C F.y z → z ∈ supp E) := by
  obtain ⟨first,last⟩ := F.hubs sub o d
  have tail := F.last
  have ends : F.tail ∈ supp E ∧ F.tail' ∈ supp E := by
    cases h : F.long
    · exact ⟨by simpa [CapFrame.tail,h] using F.ay.right_mem,by simpa [tail',h] using F.xa.left_mem⟩
    · simp only [h,ite_true] at tail
      exact ⟨by simpa [CapFrame.tail,h] using tail.1.right_mem,by simpa [tail',h] using tail.1.right_mem⟩
  have a := F.xa.right_mem
  have b := F.xb.right_mem
  exact ⟨fun z nb => ((first.nb z).1 nb).elim (fun e => e.symm ▸ a)
    (fun h => h.elim (fun e => e.symm ▸ b) (fun e => e.symm ▸ ends.1)),
    fun z nb => ((last.nb z).1 nb).elim (fun e => e.symm ▸ a)
    (fun h => h.elim (fun e => e.symm ▸ b) (fun e => e.symm ▸ ends.2))⟩

theorem nonaligned_spokes (sub : E ⊆ C) (o : Oriented C) (d : Subcubic C) (open' : F.Exposed C) :
    (∀ x, x=F.x ∨ x=F.y → ∀ a, a=F.a ∨ a=F.b → ¬ DoubleAligned C x a) ∧
    (F.long=true → ∀ x, x=F.x ∨ x=F.y → ¬ DoubleAligned C x F.t) := by
  obtain ⟨p,q,awayP,awayQ,atA,atB⟩ := F.star_ports sub o d open'
  obtain ⟨cx,cy⟩ := F.hub_neighbours sub o d
  have first {x y a t : ℕ} (hub : ∀ z, Nb C x z → z ∈ supp E) (star : Star C a x y t) (clear : t ∉ supp E) :
      ¬ DoubleAligned C x a := by
    apply no_aligned_of_one (v := y)
    intro z atX atZ
    rcases (star.nb z).1 atZ with hit | hit | hit
    · exact False.elim (o.ne_of_nb atX hit.symm)
    · exact hit
    · exact False.elim (clear (hit ▸ hub z atX))
  refine ⟨?_,?_⟩
  · rintro _ (rfl | rfl) _ (rfl | rfl)
    exacts [first cx atA awayP,first cx atB awayQ,first cy atA.swap₁ awayP,first cy atB.swap₁ awayQ]
  · intro flag
    have ends := F.last
    simp only [flag,ite_true] at ends
    have names := F.names
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,List.nodup_nil,not_or,and_true] at names
    have atT {a t : ℕ} (st : Star C a F.x F.y t) (away : t ∉ supp E) : ¬ Nb C a F.t := by
      intro nb
      rcases (st.nb _).1 nb with h | h | h
      · grind
      · grind
      · exact away (h ▸ ends.1.right_mem)
    have na := atT atA awayP
    have nb := atT atB awayQ
    obtain ⟨sx,sy⟩ := F.hubs sub o d
    have clear {x : ℕ} (st : Star C x F.a F.b F.t) : ¬ DoubleAligned C x F.t := by
      apply no_aligned_of_one (v := F.t)
      intro a near tip
      rcases (st.nb _).1 near with eq | eq | eq
      · exact False.elim (na (eq ▸ tip.symm))
      · exact False.elim (nb (eq ▸ tip.symm))
      · exact eq
    rintro x (rfl | rfl)
    · exact clear (by simpa [tail,flag] using sx)
    · exact clear (by simpa [tail',flag] using sy)

end CapFrame
end Seven
