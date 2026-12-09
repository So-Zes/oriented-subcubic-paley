module

public import Draft.Core.WordTables.B0Complete
public import Draft.Core.WordTables.B1Complete
public import Draft.Core.WordTables.E0Complete
public import Draft.Core.WordTables.E1Complete
public import Draft.Core.WordTables.E3Complete

@[expose] public section

/-!
# The B and E frontier families

Starts and all legal transitions return a state contained in the actual
nine newly computed rows. Closing one B arm gives a state of A, while
closing both B arms, or the last E arm, yields compatible actual colours.
-/

namespace Seven.TwoOpen

open CleanWindow

def profiles : Family → Array ℕ := ![B0.profiles,B1.profiles,E0.profiles,E1.profiles,E3.profiles]
def seeds : Family → Array ℕ := ![B0.seeds,B1.seeds,E0.seeds,E1.seeds,E3.seeds]

def code {g : Family} (i : Index g) := record (profiles g) i

private theorem rows {g : Family} (i : Index g) : ∃ u v, RowCheck g (profiles g) i u v := by
  fin_cases g
  exacts [B0.all_rows i,B1.all_rows i,E0.all_rows i,E1.all_rows i,E3.all_rows i]

private theorem starts (g : Family) : StartCheck g (profiles g) (seeds g) := by
  fin_cases g
  exacts [B0.starts,B1.starts,E0.starts,E1.starts,E3.starts]

theorem b_seed {g : Family} (b : isE g = false) (t : Bool) :
    ∃ i : Index g, check (code i) t false (bStart (origin g) t) = true := by
  have h := starts g
  simp only [StartCheck,b,Bool.false_eq_true,ite_false] at h
  exact ⟨_,h t⟩

theorem e_seed {g : Family} (e : isE g = true) (i : OneOpen.Index) (atSite : OneOpen.side (OneOpen.record i) = false)
    (free : OneOpen.previous (OneOpen.record i) = false) :
    ∃ j : Index g, check (code j) true false (eStart (OneOpen.record i) g) = true := by
  have h := starts g
  simp only [StartCheck,e,ite_true] at h
  exact ⟨_,h i atSite free⟩

theorem b_step {g : Family} (b : isE g = false) (i : Index g) (l : OneOpen.Letter)
    (allowed : previous (code i) = false ∨ OneOpen.pinned l = false) :
    ∃ j : Index g, check (code j) (!(side (code i))) (OneOpen.pinned l) (stepRows g (code i) l) = true := by
  obtain ⟨u,v,step,_⟩ := rows i
  have ok := step l
  rcases allowed with old | plain
  · have free : previous (record (profiles g) i) = false := old
    exact ⟨witness g u l.val,by simpa [code,stepTest,b,free] using ok⟩
  · exact ⟨witness g u l.val,by simpa [code,stepTest,b,plain] using ok⟩

theorem e_step {g : Family} (e : isE g = true) (i : Index g) (x : Colour) :
    ∃ j : Index g, check (code j) (!(side (code i))) false (stepRows g (code i) ⟨x.val,by omega⟩) = true := by
  obtain ⟨u,v,step,_⟩ := rows i
  have ok := step ⟨x.val,by omega⟩
  exact ⟨witness g u x.val,by simpa [code,stepTest,e,x.isLt.not_ge] using ok⟩

theorem b_one {g : Family} (b : isE g = false) (i : Index g) (atSite : side (code i) = false) (k : Fin 6) :
    ∃ j : OneOpen.Index, OneOpen.check (OneOpen.record j) true false (oneEnds (code i) (origin g) (fromFirst k)
      ((if fromFirst k then 0 else origin g)+delta (third k))) = true := by
  obtain ⟨u,v,_,_,endings⟩ := rows i
  have no : side (record (profiles g) i) = false := atSite
  exact ⟨OneOpen.packedIndex v k.val,by simpa [code,closed,b,no] using endings k⟩

private theorem exists_bit : ∀ m : Mask, m.val ≠ 0 → ∃ x : Colour, bit m x = true := by decide +kernel

theorem b_both {g : Family} (b : isE g = false) (i : Index g) (p : Pair) :
    ∃ x : Colour, bit (bothEnds (code i) (origin g) (delta (first p)) (origin g+delta (second p))) x = true := by
  obtain ⟨u,v,_,ends,_⟩ := rows i
  exact exists_bit _ (by simpa [code,terminal,b] using ends p)

theorem e_last {g : Family} (e : isE g = true) (i : Index g) (atSite : side (code i) = false) (q : OneOpen.Slot) :
    ∃ x : Colour, bit (eEnds (code i) (origin g) (origin g+OneOpen.arm q)) x = true := by
  obtain ⟨u,v,_,ends,_⟩ := rows i
  have col := ends (pair 0 q)
  have pos : second (pair 0 q) = q := by fin_cases q <;> rfl
  rw [terminal,ite_eq_left e,pos] at col
  exact exists_bit _ (col atSite)

end Seven.TwoOpen
