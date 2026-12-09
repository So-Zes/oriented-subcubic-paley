module

public import Draft.Core.GateStarSweep

@[expose] public section

/-! # Soundness of a finite sweep over third-star boundary assignments -/

namespace Seven.GateStar

theorem sweep_meets {c : Axes} {rad : List Nat} {p top w : Nat} {view : Array Nat}
    (inTop : top.testBit w=true) (fuel active : Nat) (still : active.testBit w=true)
    (done : sweep c rad top p view fuel active=true) :
    ∃ h : Nat, p.testBit h=true ∧ view[h]!.testBit w=true := by
  induction fuel generalizing active with
  | zero =>
    have nil : active=0 := beq_iff_eq.1 done
    simp [nil] at still
  | succ fuel ih =>
    have nonzero : active≠0 := fun zero => by simp [zero] at still
    rw [sweep,ite_eq_right nonzero] at done
    let h := (p &&& c.profile rad active.log2).log2
    by_cases present : p.testBit h=true
    · have tail : sweep c rad top p view fuel (active &&& (top ^^^ view[h]!))=true := by simpa only [ite_eq_left present,h] using done
      cases live : view[h]!.testBit w with
      | true => exact ⟨h,present,live⟩
      | false =>
        apply ih _ _ tail
        simp only [Nat.testBit_and,Nat.testBit_xor,still,inTop,live,Bool.true_xor,Bool.not_false,Bool.and_true]
    · simp only [ite_eq_right present,h] at done
      exact Bool.noConfusion done

theorem verify_meets {a b c : Shape} {fuel : Nat} (checked : verify a b c fuel=true)
    {x y w : Nat} (hx : x < Slice.size (a.bases true)) (hy : y < Slice.size (b.bases false))
    (hw : w < Slice.size (c.bases false)) :
    ∃ h : Nat, h < 343 ∧ ((a.axes true).profile (a.bases true) x).testBit h=true ∧
      ((b.axes false).profile (b.bases false) y).testBit h=true ∧ (c.view h).testBit w=true := by
  have one : (a.axes true).profile (a.bases true) x ∈ a.profiles true := List.mem_map.2 ⟨_,List.mem_range.2 hx,rfl⟩
  have two : (b.axes false).profile (b.bases false) y ∈ b.profiles false := List.mem_map.2 ⟨_,List.mem_range.2 hy,rfl⟩
  have full : (Slice.ones (c.bases false)).testBit w=true := by
    change (2^Slice.size (c.bases false)-1).testBit w=true
    rw [Nat.testBit_two_pow_sub_one]
    exact decide_eq_true hw
  obtain ⟨h,both,third⟩ := sweep_meets full fuel _ full (List.all_eq_true.1 (List.all_eq_true.1 checked _ one) _ two)
  have bound : h < 343 := by
    by_cases found : h < 343
    · exact found
    · have absent : ¬h < ((List.range 343).map c.view).toArray.size := by simpa using found
      rw [getElem!_neg ((List.range 343).map c.view).toArray h absent] at third
      change (0 : Nat).testBit w=true at third
      simp at third
  rw [Nat.testBit_and,Bool.and_eq_true] at both
  refine ⟨h,bound,both.1,both.2,?_⟩
  have inside : h < ((List.range 343).map c.view).toArray.size := by simpa using bound
  rw [getElem!_pos ((List.range 343).map c.view).toArray h inside,List.getElem_toArray,List.getElem_map,List.getElem_range] at third
  exact third

end Seven.GateStar
