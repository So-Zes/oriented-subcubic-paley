module

public import Draft.Core.TwoOpenClosing
public import Draft.Core.WordSymmetry

@[expose] public section

/-! # Closing either initial run in the fixed coordinates of its companion

The survivor has anchor zero. The anchor of the run being closed may
have any of seven colours. Each affine chart records the order of the
two canonical ports and the rotation of the three surviving arm colours.
-/

variable {scalarRows : Seven.OneOpen.State → ℕ}

namespace Seven.ShortRun

open Finset CleanWindow PathWord OneOpen

abbrev Label := PathWord.Colour

def swapped : Label → Bool := ![false,false,false,true,false,true,true]
def factor : Label → Label := ![1,1,4,2,2,4,1]
def back : Label → OneOpen.Slot := ![0,0,1,2,2,1,0]
def family (c : Label) : TwoOpen.Family := if c=0 then 0 else 1
def shift (c : Label) : Label := if swapped c then TwoOpen.origin (family c) else 0
def affine (c x : Label) := factor c*x+shift c

def longColour (c : Label) (p : TwoOpen.Pair) : Label :=
  if swapped c then TwoOpen.origin (family c)+arm (TwoOpen.second p) else arm (TwoOpen.first p)

def shortColour (c : Label) (p : TwoOpen.Pair) : Label :=
  if swapped c then arm (TwoOpen.first p) else TwoOpen.origin (family c)+arm (TwoOpen.second p)

theorem charts : (∀ c, Aut (affine c)) ∧ (∀ c, TwoOpen.isE (family c)=false) ∧
    (∀ c, affine c c = if swapped c then 0 else TwoOpen.origin (family c)) ∧
    (∀ c j, affine c (arm (j+back c))=shift c+arm j) ∧
    (∀ c x, affine c (arm (back c)*x)=x+shift c) ∧
    (∀ c p, paley (affine c c) (shortColour c p)) := by
  unfold Aut
  decide +kernel

private theorem translate : ∀ x y k : Label, paley x y → paley (x+k) (y+k) := by decide +kernel

open scoped Classical

noncomputable def survivors (c r : Label) (U : TwoOpen.Front) : OneOpen.Front :=
  let M := TwoOpen.afterOne U (TwoOpen.origin (family c)) (swapped c) (affine c r)
  fun j => univ.filter fun x => ∃ a, ∃ y ∈ M a, j=a+back c ∧ x=arm (back c)*y

theorem covered [OneOpen.Tables scalarRows] [TwoOpen.Tables scalarRows] {c r : Label} {U : TwoOpen.Front} {p : Bool}
    (old : TwoOpen.Covered (family c) false p U) (edge : paley r c) :
    OneOpen.Covered true false (survivors c r U) := by
  have endArc := charts.1 c r c edge
  rw [charts.2.2.1] at endArc
  have state := TwoOpen.close_one (charts.2.1 c) old (swapped c) endArc
  exact OneOpen.Tables.scale state (back c) (fun j x hx => mem_filter.2 ⟨mem_univ _,j,x,hx,rfl,rfl⟩)

theorem read {c r x : Label} {U : TwoOpen.Front} {j : OneOpen.Slot} (member : x ∈ survivors c r U j) :
    ∃ p w b, w ∈ U p ∧ longColour c p=affine c (arm j) ∧ paley (shortColour c p) b ∧
      paley b (affine c r) ∧ paley w b ∧ paley w (affine c x) := by
  obtain ⟨a,y,hy,rfl,rfl⟩ := (mem_filter.1 member).2
  obtain ⟨z,hz,zy⟩ := mem_spread.1 hy
  have use := (mem_filter.1 hz).2
  rw [charts.2.2.2.1 c a,charts.2.2.2.2.1 c y]
  cases side : swapped c with
  | false =>
    simp only [side,Bool.false_eq_true,ite_false] at use
    obtain ⟨i,inside,b,ab,br,zb⟩ := use
    obtain ⟨l,r'⟩ := TwoOpen.split_pair a i
    refine ⟨TwoOpen.pair a i,z,b,inside,?_,?_,br,zb,?_⟩
    · simp only [longColour,shift,side,Bool.false_eq_true,ite_false,l,zero_add]
    · simpa only [shortColour,side,Bool.false_eq_true,ite_false,r'] using ab
    · simpa only [shift,side,Bool.false_eq_true,ite_false,add_zero] using (incident_true.1 zy)
  | true =>
    simp only [side,ite_true] at use
    obtain ⟨i,inside,b,ab,br,zb⟩ := use
    obtain ⟨l,r'⟩ := TwoOpen.split_pair i a
    refine ⟨TwoOpen.pair i a,z+TwoOpen.origin (family c),b,inside,?_,?_,br,zb,?_⟩
    · simp only [longColour,shift,side,ite_true,r']
    · simpa only [shortColour,side,ite_true,l] using ab
    · simpa only [shift,side,ite_true] using translate z y (TwoOpen.origin (family c)) (incident_true.1 zy)

theorem start (c : Label) (p : TwoOpen.Pair) (x : Label) :
    x ∈ row true (arm (TwoOpen.first p)) ∩ row true (TwoOpen.origin (family c)+arm (TwoOpen.second p)) ↔
    x ∈ row true (longColour c p) ∩ row true (shortColour c p) := by
  cases side : swapped c <;> simp [longColour,shortColour,side,and_comm]

end Seven.ShortRun
