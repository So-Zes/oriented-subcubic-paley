module

public import Draft.Core.SevenBits
public import Draft.Core.ThroughColourMasks
public import Draft.Core.ThroughArm

@[expose] public section

/-!
# Reading the seven signs and gluing the two pentagon charts

Orient the first rim edge forward. At the opposite through site the
two adjacent signs agree. The orientation word then records one more
rim sign and the five external incidences.
-/

namespace Seven.Through
open Colour LimbMasks

structure Drawing (G : Finset (ℕ × ℕ)) (v s : Fin 5 → ℕ) (w : Signs) : Prop where
  first : SArc G true (v 0) (v 1)
  second : SArc G (w.val.testBit 0) (v 1) (v 2)
  third : SArc G (w.val.testBit 0) (v 2) (v 3)
  fourth : SArc G (w.val.testBit 1) (v 3) (v 4)
  fifth : SArc G true (v 4) (v 0)
  spoke : ∀ j : Fin 4, SArc G (w.val.testBit (2+j.val)) (v j.succ) (s j.succ)
  arm : SArc G (w.val.testBit 6) (s 0) (v 0)

variable {G : Finset (ℕ × ℕ)} {v s : Fin 5 → ℕ} {w : Signs} {p r : ℕ}

theorem read (rim : Rim G v s) (o : Oriented G) (forward : (v 0,v 1) ∈ G) (last : (v 4,v 0) ∈ G)
    (middle : ThroughAt G (v 1) (v 2) (v 3)) : ∃ w, Drawing G v s w := by
  obtain ⟨w,d₀,d₁,d₂,d₃,d₄,d₅,d₆⟩ := seven_bits (dir G (v 1) (v 2)) (dir G (v 3) (v 4))
    (dir G (v 1) (s 1)) (dir G (v 2) (s 2)) (dir G (v 3) (s 3)) (dir G (v 4) (s 4))
    (dir G (s 0) (v 0))
  have agree : dir G (v 1) (v 2) = dir G (v 2) (v 3) := by
    rcases middle with ⟨a,b⟩ | ⟨b,a⟩
    · simp [dir,a,b]
    · simp [dir,o _ _ a,o _ _ b]
  refine ⟨w,sarc_true.2 forward,?_,?_,?_,sarc_true.2 last,?_,?_⟩
  · exact d₀.symm ▸ sarc_dir (rim.step 1)
  · rw [d₀,agree]
    exact sarc_dir (rim.step 2)
  · exact d₁.symm ▸ sarc_dir (rim.step 3)
  · intro j
    fin_cases j
    · exact d₂.symm ▸ sarc_dir (rim.port 1)
    · exact d₃.symm ▸ sarc_dir (rim.port 2)
    · exact d₄.symm ▸ sarc_dir (rim.port 3)
    · exact d₅.symm ▸ sarc_dir (rim.port 4)
  · exact d₆.symm ▸ sarc_dir (rim.port 0).symm

namespace Drawing
variable (q : Drawing G v s w) (o : Oriented G) {a : Fin 5 → C} {b : Tail}
include q o

private theorem edges (fit : RingFit w a b) : ∀ e ∈ pentagon.inner,
    incident (dir G (v e.1) (v e.2)) (a e.1) (a e.2) := by
  intro e he
  change e ∈ [(0,1),(1,2),(2,3),(3,4),(4,0)] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl
  · exact (q.first.eq_dir o) ▸ fit.first
  · exact (q.second.eq_dir o) ▸ fit.second
  · exact (q.third.eq_dir o) ▸ fit.third
  · exact (q.fourth.eq_dir o) ▸ fit.fourth
  · exact (q.fifth.eq_dir o) ▸ fit.fifth

private theorem ports_fit (fit : RingFit w a b) (j : Fin 4) :
    incident (dir G (v j.succ) (s j.succ)) (a j.succ) (b j) := by
  rw [← (q.spoke j).eq_dir o]
  fin_cases j
  · exact fit.port1
  · exact fit.port2
  · exact fit.port3
  · exact fit.port4

theorem restore_five (rim : Rim G v s) {f : ℕ → C} (map : QMap (del G (range v)) f)
    (fit : FiveFit w a (f ∘ s)) : Maps G := by
  apply rim.chart.patch.maps_dir o map Finset.Subset.rfl a (q.edges o fit.1)
  intro e he
  obtain ⟨j,_,rfl⟩ := List.mem_map.1 he
  refine Fin.cases ?_ (fun k => q.ports_fit o fit.1 k) j
  exact (q.arm.symm.eq_dir o) ▸ incident_not.2 fit.2

theorem restore_six (arm : Arm G v s p r) (graph : C4C G) (girth : Girth5 G) (sep : NoSharedPentagon G)
    {f : ℕ → C} (map : QMap (del G (range (inside v s))) f) {x : C}
    (fit : SixFit w a x (f ∘ ports s p r)) : Maps G := by
  have first := (sarc_false.2 arm.incoming : SArc G false (s 0) p).eq_dir o
  have last := (sarc_true.2 arm.outgoing : SArc G true (s 0) r).eq_dir o
  apply (arm.patch graph girth sep).maps_dir o map Finset.Subset.rfl (Fin.snoc a x)
  · intro e he
    change e ∈ [(0,1),(1,2),(2,3),(3,4),(4,0),(0,5)] at he
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl
    · exact q.edges o fit.1 (0,1) (by decide)
    · exact q.edges o fit.1 (1,2) (by decide)
    · exact q.edges o fit.1 (2,3) (by decide)
    · exact q.edges o fit.1 (3,4) (by decide)
    · exact q.edges o fit.1 (4,0) (by decide)
    · exact (q.arm.symm.eq_dir o) ▸ incident_not.2 fit.2.2.2
  · intro e he
    obtain ⟨j,_,rfl⟩ := List.mem_map.1 he
    fin_cases j
    · exact first ▸ fit.2.1
    · exact last ▸ fit.2.2.1
    · exact q.ports_fit o fit.1 0
    · exact q.ports_fit o fit.1 1
    · exact q.ports_fit o fit.1 2
    · exact q.ports_fit o fit.1 3

end Drawing
end Seven.Through
