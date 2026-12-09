module

public import Draft.Core.ModelMarks

@[expose] public section

/-!
# Four marked edges attached to two adjacent sites

A certificate identifies one short cycle or two pentagons at a common
edge. The model uses slots 0–7 for the old vertices, 8–11 for the marks,
and 12–13 for the two sites. Its bit mask describes unoriented incidence.
-/

namespace Seven.TwoSites
open PairTable

abbrev Vertex := Fin 16
abbrev Arc := Vertex × Vertex

def liftSlot (s : RunTable.Slot) : Vertex := ⟨RunTable.num s,(RunTable.num_bound s).trans (by decide)⟩
def mid (i : Fin 4) : Vertex := ⟨8+i.val,by omega⟩
def side (b : Bool) : Vertex := if b then 13 else 12

def frame (l ms : List Edge) (s : ℕ) : List Arc :=
  (MarkTable.expand l ms).map (Prod.map liftSlot liftSlot) ++ [(12,13)] ++
    (List.finRange 4).map fun i => (mid i,side (s.testBit i.val))

def index (p : Arc) : ℕ := 16*p.1.val + p.2.val

private theorem index_inj : Function.Injective index := by
  rintro ⟨a,b⟩ ⟨c,d⟩ eq
  change 16*a.val+b.val = 16*c.val+d.val at eq
  have := b.isLt
  have := d.isLt
  exact Prod.ext (Fin.ext (show a.val = c.val by omega)) (Fin.ext (show b.val = d.val by omega))

def pack : List Arc → ℕ
  | [] => 0
  | e::l => (2^index e) ||| pack l

private theorem pack_bit (l : List Arc) (p : Arc) : (pack l).testBit (index p) = true ↔ p ∈ l := by
  induction l with
  | nil => simp [pack]
  | cons e l ih =>
    simp only [pack,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_two_pow,decide_eq_true_eq,
      index_inj.eq_iff,ih,List.mem_cons]
    exact or_congr eq_comm Iff.rfl

def near (m : ℕ) (a b : Vertex) : Bool := m.testBit (index (a,b)) || m.testBit (index (b,a))

private theorem near_sound {l : List Arc} {a b : Vertex} (h : near (pack l) a b = true) :
    Nb l.toFinset a b := by simpa [near,pack_bit,Nb] using h

def path (m : ℕ) (x a b c y : Vertex) : Bool := decide ([x,a,b,c,y].Nodup) &&
  near m x a && near m a b && near m b c && near m c y

private theorem path_sound {l : List Arc} {x a b c y : Vertex}
    (h : path (pack l) x a b c y = true) : PentPath l.toFinset x a b c y := by
  simp only [path,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨d,xa⟩,ab⟩,bc⟩,cy⟩ := h
  exact ⟨d,near_sound xa,near_sound ab,near_sound bc,near_sound cy⟩

inductive Witness where
  | tri (a b c : Vertex)
  | quad (a b c d : Vertex)
  | fork (x y a b c d e f : Vertex)
  deriving Inhabited

def Witness.fits (m : ℕ) : Witness → Bool
  | .tri a b c => near m a b && near m b c && near m a c
  | .quad a b c d => decide (a ≠ c ∧ b ≠ d) && near m a b && near m b c && near m c d && near m d a
  | .fork x y a b c d e f => decide ((a,b,c) ≠ (d,e,f)) && near m x y &&
      path m x a b c y && path m x d e f y

theorem Witness.conflict {l : List Arc} (w : Witness) (h : w.fits (pack l) = true) :
    ¬ Girth5 l.toFinset ∨ ¬ NoSharedPentagon l.toFinset := by
  cases w with
  | tri a b c =>
    simp only [fits,Bool.and_eq_true] at h
    exact Or.inl fun g => g.three _ _ _ (near_sound h.1.1) (near_sound h.1.2) (near_sound h.2)
  | quad a b c d =>
    simp only [fits,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨ac,bd⟩,ab⟩,bc⟩,cd⟩,da⟩ := h
    exact Or.inl fun g => g.four a b c d ac bd (near_sound ab) (near_sound bc) (near_sound cd) (near_sound da)
  | fork x y a b c d e f =>
    simp only [fits,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨⟨diff,xy⟩,p⟩,q⟩ := h
    refine Or.inr fun sep => ?_
    obtain ⟨rfl,rfl,rfl⟩ := sep _ _ _ _ _ _ _ _ (near_sound xy) (path_sound p) (path_sound q)
    exact diff rfl

/-- Each row contains sixteen byte indices, one for every attachment to the two sites. -/
def verified (pool : Array Witness) (rows : Array ℕ) (l : List Edge) : Bool :=
  ((l.sublistsLen 4).zipIdx).all fun (ms,i) => (List.range 16).all fun j =>
    let w := (rows[i]?.getD 0 >>> (8*j)) % 256
    (pool[w]?.getD default).fits (pack (frame l ms j))

theorem verified_sound {l ms : List Edge} {pool : Array Witness} {rows : Array ℕ}
    (cert : verified pool rows l = true) (sub : ms.Sublist l) (len : ms.length = 4)
    (j : ℕ) (hj : j < 16) :
    ¬ Girth5 (frame l ms j).toFinset ∨ ¬ NoSharedPentagon (frame l ms j).toFinset := by
  have member : ms ∈ l.sublistsLen 4 := len ▸ List.mem_sublistsLen_self sub
  obtain ⟨i,hi,eq⟩ := List.mem_iff_getElem.1 member
  have pair : (ms,i) ∈ (l.sublistsLen 4).zipIdx := by
    rw [List.mem_zipIdx_iff_getElem?]
    exact (List.getElem?_eq_getElem hi).trans (congrArg some eq)
  have ok := List.all_eq_true.1 (List.all_eq_true.1 cert (ms,i) pair) j (List.mem_range.2 hj)
  exact Witness.conflict _ ok

end Seven.TwoSites
