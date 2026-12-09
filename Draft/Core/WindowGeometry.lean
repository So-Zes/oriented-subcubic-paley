module

public import Draft.Core.CycleChart
public import Draft.Core.Pentagon
public import Draft.Parts.Arcs.Transport

@[expose] public section

/-!
# Choosing the three independent middle origins

If consecutive pairs of origins at distance two were adjacent, the two
resulting pentagons would share the middle edge of the cycle. Shifting
the indices by one therefore gives a window with three independent origins.
-/

namespace Seven.CleanWindow

variable {G : Finset (ℕ × ℕ)} {K : Finset ℕ} {s : Bool} {k : ℕ}

namespace CycleChart

theorem member (q : CycleChart G K s k) (i : Site k) : q.v i ∈ K := (q.listed _).2 ⟨i,rfl⟩

theorem different (q : CycleChart G K s k) (i j : Site k) : q.v i ≠ q.o j :=
  fun eq => q.outside j (eq ▸ q.member i)

def rebase (q : CycleChart G K s k) (a : Site k) : CycleChart G K s k where
  v i := q.v (a+i)
  o i := q.o (a+i)
  inj := fun _ _ h => add_left_cancel (q.inj h)
  listed w := (q.listed w).trans ⟨fun ⟨j,h⟩ => ⟨j-a,by simpa using h⟩,fun ⟨j,h⟩ => ⟨a+j,h⟩⟩
  along i := by simpa only [add_assoc] using q.along (a+i)
  star i := by simpa only [add_sub_assoc,add_assoc] using q.star (a+i)
  outside i := q.outside (a+i)
  spoke i := q.spoke (a+i)
  smooth i := q.smooth (a+i)

def reverse (q : CycleChart G K s k) : CycleChart (rev G) K (!s) k where
  v := q.v
  o := q.o
  inj := q.inj
  listed := q.listed
  along i := sarc_rev.2 (by simpa using q.along i)
  star i := ⟨(q.star i).ab,(q.star i).ac,(q.star i).bc,fun w => nb_rev.trans ((q.star i).nb w)⟩
  outside := q.outside
  spoke i := by simpa using q.spoke i
  smooth i h := q.smooth i (blocks_rev.1 h)

theorem consecutive (q : CycleChart G K s k) (girth : Girth5 G) (i : Site k) :
    q.o i ≠ q.o (i+1) ∧ ¬ Nb G (q.o i) (q.o (i+1)) :=
  girth.consecutive_ports (q.along i).nb (q.star i).nb₃ (q.star _).nb₃ (q.different i (i+1)) (q.different (i+1) i)

theorem two_away (q : CycleChart G K s k) (girth : Girth5 G) {i j b : Site k}
    (ij : i ≠ j) (ib : Nb G (q.v i) (q.v b)) (bj : Nb G (q.v b) (q.v j)) : q.o i ≠ q.o j := by
  intro eq
  exact girth.four (q.v i) (q.v b) (q.v j) (q.o i) (q.inj.ne ij) (q.different b i)
    ib bj (eq ▸ (q.star j).nb₃) (q.star i).nb₃.symm

private theorem no_pair {a b c d p q r t : ℕ} (sep : NoSharedPentagon G) (girth : Girth5 G)
    (nd : [a,b,c,d].Nodup) (old : ∀ v ∈ [a,b,c,d], v ∈ K)
    (ext : ∀ v ∈ [p,q,r,t], v ∉ K) (ab : Nb G a b) (bc : Nb G b c) (cd : Nb G c d)
    (ap : Nb G a p) (bq : Nb G b q) (cr : Nb G c r) (dt : Nb G d t)
    (pr : Nb G p r) (qt : Nb G q t) : False := by
  have pri := girth.nb_ne pr
  have qti := girth.nb_ne qt
  have ak := old a (by simp)
  have bk := old b (by simp)
  have ck := old c (by simp)
  have dk := old d (by simp)
  have pk := ext p (by simp)
  have qk := ext q (by simp)
  have rk := ext r (by simp)
  have tk := ext t (by simp)
  have one : PentPath G b a p r c := by
    refine ⟨?_,ab.symm,ap,pr,cr.symm⟩
    simp only [List.nodup_cons,List.mem_cons,not_or] at nd ⊢
    grind
  have two : PentPath G b q t d c := by
    refine ⟨?_,bq,qt,dt.symm,cd.symm⟩
    simp only [List.nodup_cons,List.mem_cons,not_or] at nd ⊢
    grind
  exact qk ((sep _ _ _ _ _ _ _ _ bc one two).1 ▸ ak)

private theorem numbers (k : ℕ) : [(1 : Site k),2,3,4].Nodup ∧
    ((1 : Site k)+1=2) ∧ ((2 : Site k)+1=3) ∧ ((3 : Site k)+1=4) ∧ ((1 : Site k)+3=4) := by
  simp (disch := omega) [List.nodup_cons,Fin.ext_iff,Fin.val_add,Nat.mod_eq_of_lt]

/-- The cyclic window is chosen before assigning any exterior colour. -/
theorem choose_window (q : CycleChart G K s k) (girth : Girth5 G) (sep : NoSharedPentagon G) :
    ∃ q' : CycleChart G K s k, ¬ Nb G (q'.o 1) (q'.o 3) := by
  by_cases h : Nb G (q.o 1) (q.o 3)
  · obtain ⟨nd,e₁,e₂,e₃,e₄⟩ := numbers k
    refine ⟨q.rebase 1,?_⟩
    change ¬ Nb G (q.o (1+1)) (q.o (1+3))
    rw [e₁,e₄]
    apply no_pair (K := K) sep girth (by simpa using nd.map q.inj) _ _
      (e₁ ▸ (q.along 1).nb) (e₂ ▸ (q.along 2).nb) (e₃ ▸ (q.along 3).nb)
      (q.star 1).nb₃ (q.star 2).nb₃ (q.star 3).nb₃ (q.star 4).nb₃ h
    · intro v hv
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
      rcases hv with rfl | rfl | rfl | rfl <;> apply q.member
    · intro v hv
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
      rcases hv with rfl | rfl | rfl | rfl <;> apply q.outside
  · exact ⟨q,h⟩

end CycleChart
end Seven.CleanWindow
