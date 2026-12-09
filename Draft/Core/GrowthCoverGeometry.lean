module

public import Draft.Core.BoundedMenuMasks

@[expose] public section

/-! Reading the six explicit new colours and undoing the normalization of the first boundary site. -/

namespace Seven.Bounded.GrowthSupport
open SquareMasks

private theorem digits : ∀ a b c : Fin 7,
    point (49*a.val+7*b.val+c.val) 1=a ∧
    point (49*a.val+7*b.val+c.val) 2=b ∧
    point (49*a.val+7*b.val+c.val) 3=c := by decide +kernel

private theorem point_index : ∀ a b c : Fin 7,
    index (point (49*a.val+7*b.val+c.val))=49*a.val+7*b.val+c.val := by decide +kernel

private theorem undo (b : Labels) : (fun k => point (number b) k + b 0)=b := by
  obtain ⟨a,c,d⟩ := digits (b 1-b 0) (b 2-b 0) (b 3-b 0)
  funext k
  fin_cases k
  · exact zero_add _
  · exact (congrArg (· + b 0) a).trans (sub_add_cancel _ _)
  · exact (congrArg (· + b 0) c).trans (sub_add_cancel _ _)
  · exact (congrArg (· + b 0) d).trans (sub_add_cancel _ _)

private theorem arc_sound : ∀ a b : Fin 7, arcTest a b=true ↔ paley a b := by decide +kernel

private theorem directed_sound : ∀ (s : Bool) (a b : Fin 7),
    directed s a b=true ↔ incident s a b := by decide +kernel

theorem Row.fits {r : Row} {w : ℕ} (checked : r.test w = true) :
    SquareGrow.Fits r.o r.i r.j r.x r.y (point (boundary w)) := by
  simp only [Row.test,Bool.and_eq_true] at checked
  obtain ⟨link,pi,qj,checks⟩ := checked
  have atSite (k : Fin 4) := Bool.and_eq_true_iff.1
    (List.all_eq_true.1 checks k (List.mem_finRange _))
  exact ⟨label w 0,label w 1,corner w,
    (arc_sound ..).1 link,(directed_sound ..).1 pi,(directed_sound ..).1 qj,
    fun k => (directed_sound ..).1 (atSite k).1,
    fun k => (directed_sound ..).1 (atSite k).2⟩

theorem Row.accepted {r : Row} (checked : r.checked=true) (s : Strategy)
    (base_eq : s.mask=base r.group)
    (inside : ∀ b, s.Realizes b → SquareGrow.Fits r.o r.i r.j r.x r.y b)
    {b : Labels} (hit : (cover r.group).testBit (number b)=true) :
    SquareGrow.Fits r.o r.i r.j r.x r.y b := by
  have normalized : SquareGrow.Fits r.o r.i r.j r.x r.y (point (number b)) := by
    rw [cover,Nat.testBit_or,Bool.or_eq_true] at hit
    rcases hit with old | more
    · apply inside
      apply (Strategy.mask_bit (show point (number b) 0=0 from rfl) s).1
      have e : index (point (number b))=number b := point_index (b 1-b 0) (b 2-b 0) (b 3-b 0)
      rwa [base_eq,e]
    · have validated := Bool.and_eq_true_iff.1 checked
      rw [← beq_iff_eq.mp validated.1] at more
      obtain ⟨w,mem,e⟩ := (bit_eq _ _).1 more
      have h := (Row.fits (r:=r) (w:=w) (List.all_eq_true.1 validated.2 w mem))
      rwa [e] at h
  simpa only [undo b] using normalized.translate (b 0)

end Seven.Bounded.GrowthSupport
