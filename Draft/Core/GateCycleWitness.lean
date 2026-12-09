module

public import Draft.Core.GatePackedModel

@[expose] public section

/-!
# Sparse tests excluding illegal edge-mode patterns

A probe prescribes modes only on the edges supporting its short cycle
or its two pentagons. Any completion of those modes contains the same
forbidden configuration. The witnesses have integral printed vertex names.
-/

namespace Seven.GateCore

open Finset GateTable PairTable

structure CycleProbe where
  guard : ℕ
  walk : ℕ

namespace CycleProbe

def digit (p : CycleProbe) (k : ℕ) : ℕ := (p.guard >>> (2*k)) &&& 3

def Matches (p : CycleProbe) (j : Tag) (s : Edge → Mode) : Prop :=
  ∀ k : Fin (arcs j).length, p.digit k=0 ∨ p.digit k=1+symbol (s (arcs j)[k.val])

instance (p : CycleProbe) (j : Tag) (s : Edge → Mode) : Decidable (p.Matches j s) := by
  unfold Matches
  infer_instance

def fragment (p : CycleProbe) (j : Tag) : Finset (Vertex (Fin 8) × Vertex (Fin 8)) :=
  Finset.univ.biUnion fun k : Fin (arcs j).length =>
    let d := p.digit k
    if d=0 then ∅ else links (fromDigit (d-1)) (arcs j)[k.val]

theorem fragment_sub {p : CycleProbe} {j : Tag} {s : Edge → Mode} (fits : p.Matches j s) :
    p.fragment j ⊆ skeleton (arcs j).toFinset s := by
  intro e he
  obtain ⟨k,_,wire⟩ := mem_biUnion.1 he
  by_cases unused : p.digit k=0
  · simp [unused] at wire
  · have eq := (fits k).resolve_left unused
    have read : fromDigit (p.digit k-1)=s (arcs j)[k.val] := by
      rw [eq,Nat.add_sub_cancel_left]
      cases s (arcs j)[k.val] <;> rfl
    apply mem_biUnion.2
    exact ⟨_,List.mem_toFinset.2 (List.getElem_mem k.isLt),by simpa only [ite_eq_right unused,read] using wire⟩

def vertex (j : Tag) (n : ℕ) : Vertex (Fin 8) :=
  if n < 8 then .inl (Fin.ofNat 8 n) else .inr ((arcs j).getD ((n-8)/2) (0,0),n%2==1)

def site (p : CycleProbe) (j : Tag) (i : ℕ) := vertex j ((p.walk >>> (2+5*i)) &&& 31)

private instance {V : Type*} [DecidableEq V] (A : Finset (V × V)) (u v : V) : Decidable (Nb A u v) := by
  unfold Nb
  infer_instance

private instance {V : Type*} [DecidableEq V] (A : Finset (V × V)) (u a b c v : V) : Decidable (PentPath A u a b c v) := by
  unfold PentPath
  infer_instance

def Hit (p : CycleProbe) (j : Tag) : Prop :=
  let v := p.site j
  let A := p.fragment j
  match p.walk%4 with
  | 0 => Nb A (v 0) (v 1) ∧ Nb A (v 1) (v 2) ∧ Nb A (v 0) (v 2)
  | 1 => v 0≠v 2 ∧ v 1≠v 3 ∧ Nb A (v 0) (v 1) ∧ Nb A (v 1) (v 2) ∧ Nb A (v 2) (v 3) ∧ Nb A (v 3) (v 0)
  | _ => Nb A (v 0) (v 1) ∧ PentPath A (v 0) (v 2) (v 3) (v 4) (v 1) ∧
    PentPath A (v 0) (v 5) (v 6) (v 7) (v 1) ∧ ¬ (v 2=v 5 ∧ v 3=v 6 ∧ v 4=v 7)

instance (p : CycleProbe) (j : Tag) : Decidable (p.Hit j) := by
  unfold Hit
  dsimp only
  split <;> infer_instance

theorem excluded {p : CycleProbe} {j : Tag} {s : Edge → Mode} (hit : p.Hit j)
    (girth : Girth5 (skeleton (arcs j).toFinset s)) (sep : NoSharedPentagon (skeleton (arcs j).toFinset s)) :
    ¬p.Matches j s := by
  intro fits
  have sub := fragment_sub fits
  unfold Hit at hit
  dsimp only at hit
  split at hit
  · obtain ⟨ab,bc,ac⟩ := hit
    exact girth.three _ _ _ (ab.mono sub) (bc.mono sub) (ac.mono sub)
  · obtain ⟨ac,bd,ab,bc,cd,da⟩ := hit
    exact girth.four _ _ _ _ ac bd (ab.mono sub) (bc.mono sub) (cd.mono sub) (da.mono sub)
  · obtain ⟨xy,first,last,diff⟩ := hit
    exact diff (sep _ _ _ _ _ _ _ _ (xy.mono sub) (first.mono sub) (last.mono sub))

end CycleProbe
end Seven.GateCore
