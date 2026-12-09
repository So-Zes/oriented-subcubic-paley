module

public import Draft.Core.GateProbeNumbers
public import Draft.Core.GateCycleWitness
public import Draft.Core.GateMarkedBudget

@[expose] public section

/-! # Interpreting integral witnesses for short cycles of a partially marked printed gate -/

namespace Seven.GateCore.CycleProbe

open Finset GateTable

private theorem printed : ∀ j : Tag, GateBits.models[j.val]!.arcs=numbers j := by decide +kernel

private theorem distinct_names : ∀ j : Tag,
    (List.ofFn fun i : Fin (8+2*(arcs j).length) => vertex j i.val).Nodup := by decide +kernel

private theorem site_inj (j : Tag) {a b : Nat} (ha : a < 8+2*(arcs j).length)
    (hb : b < 8+2*(arcs j).length) (eq : vertex j a=vertex j b) : a=b := by
  have inj : Function.Injective (fun i : Fin (8+2*(arcs j).length) => vertex j i.val) :=
    List.nodup_ofFn.1 (distinct_names j)
  have same : (⟨a,ha⟩ : Fin (8+2*(arcs j).length))=⟨b,hb⟩ := inj eq
  exact congrArg Fin.val same

/-- Each of the two private site numbers belongs to its own printed edge.
Only the edge index and its four possible digits occur in this check. -/
private theorem wires_valid : ∀ (j : Tag) (i : Fin (arcs j).length) (d : Fin 4),
    (GateProbe.wires ((arcs j)[i.val].1.val,(arcs j)[i.val].2.val) i.val d.val).all
      (fun e => decide ((vertex j e.1,vertex j e.2) ∈ links (fromDigit (d.val-1)) (arcs j)[i.val]))=true := by
  decide +kernel

private theorem read_wire {j : Tag} {p : CycleProbe} {e : Nat × Nat}
    (hit : e ∈ GateProbe.fragment (numbers j) p.guard) : (vertex j e.1,vertex j e.2) ∈ p.fragment j := by
  obtain ⟨i,_,member⟩ := List.mem_flatMap.1 hit
  have bound : i.val < (arcs j).length := by simpa [numbers] using i.isLt
  let k : Fin (arcs j).length := ⟨i.val,bound⟩
  let d := p.digit k.val
  have room : d < 4 := Nat.lt_of_le_of_lt Nat.and_le_right (by decide : 3 < 4)
  have one : e ∈ GateProbe.wires ((arcs j)[k.val].1.val,(arcs j)[k.val].2.val) k.val d := by
    change e ∈ GateProbe.wires ((arcs j)[i.val].1.val,(arcs j)[i.val].2.val) i.val (GateProbe.digit p.guard i.val)
    simpa only [numbers,List.getElem_map] using member
  have used : d≠0 := by
    intro zero
    simp [zero,GateProbe.wires] at one
  have physical := of_decide_eq_true (List.all_eq_true.1 (wires_valid j k ⟨d,room⟩) e one)
  apply mem_biUnion.2
  refine ⟨k,mem_univ _,?_⟩
  change (vertex j e.1,vertex j e.2) ∈ (if d=0 then ∅ else links (fromDigit (d-1)) (arcs j)[k.val])
  rw [ite_eq_right used]
  exact physical

private theorem read_near {j : Tag} {p : CycleProbe} {x y : Nat}
    (hit : GateProbe.Near (GateProbe.fragment (numbers j) p.guard) x y) :
    Nb (p.fragment j) (vertex j x) (vertex j y) :=
  hit.elim (fun h => Or.inl (read_wire h)) (fun h => Or.inr (read_wire h))

private theorem read_five {j : Tag} {p : CycleProbe} {x a b c y : Nat}
    (room : ∀ z ∈ [x,a,b,c,y], z < 8+2*(arcs j).length)
    (h : GateProbe.Five (GateProbe.fragment (numbers j) p.guard) x a b c y) :
    PentPath (p.fragment j) (vertex j x) (vertex j a) (vertex j b) (vertex j c) (vertex j y) :=
  ⟨List.Nodup.map_on (fun s hs t ht eq => site_inj j (room s hs) (room t ht) eq) h.1,
    read_near h.2.1,read_near h.2.2.1,read_near h.2.2.2.1,read_near h.2.2.2.2⟩

theorem hit_of_numbers {j : Tag} {p : CycleProbe} (good : GateProbe.Valid (numbers j) (p.guard,p.walk)) :
    p.Hit j := by
  obtain ⟨bounds,shape⟩ := good
  let v := GateProbe.site p.walk
  have room (i : Fin 8) : v i.val < 8+2*(arcs j).length := by
    simpa only [numbers,List.length_map] using bounds i
  have inject (i k : Fin 8) (eq : p.site j i.val=p.site j k.val) : v i.val=v k.val :=
    site_inj j (room i) (room k) eq
  have pent (x a b c y : Fin 8)
      (path : GateProbe.Five (GateProbe.fragment (numbers j) p.guard) (v x) (v a) (v b) (v c) (v y)) :
      PentPath (p.fragment j) (p.site j x) (p.site j a) (p.site j b) (p.site j c) (p.site j y) := by
    apply read_five _ path
    intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl
    all_goals first | exact room x | exact room a | exact room b | exact room c | exact room y
  match tag : p.walk%4 with
  | 0 =>
    simp only [GateProbe.Shape,tag] at shape
    simp only [Hit,tag]
    exact ⟨read_near shape.1,read_near shape.2.1,read_near shape.2.2⟩
  | 1 =>
    simp only [GateProbe.Shape,tag] at shape
    simp only [Hit,tag]
    exact ⟨fun h => shape.1 (inject 0 2 h),fun h => shape.2.1 (inject 1 3 h),
      read_near shape.2.2.1,read_near shape.2.2.2.1,read_near shape.2.2.2.2.1,read_near shape.2.2.2.2.2⟩
  | n+2 =>
    simp only [GateProbe.Shape,tag] at shape
    simp only [Hit,tag]
    exact ⟨read_near shape.1,pent 0 2 3 4 1 shape.2.1,pent 0 5 6 7 1 shape.2.2.1,
      fun h => shape.2.2.2 ⟨inject 2 5 h.1,inject 3 6 h.2.1,inject 4 7 h.2.2⟩⟩

theorem sound_of_checked {j : Tag} {rs : List (Nat × Nat)} (valid : GateProbe.checked j.val rs=true) :
    rs.all (fun e => decide ((⟨e.1,e.2⟩ : CycleProbe).Hit j))=true := by
  apply List.all_eq_true.2
  intro e he
  have read := of_decide_eq_true (List.all_eq_true.1 valid e he)
  rw [printed] at read
  exact decide_eq_true (hit_of_numbers read)

/-- Numbered punctures for the thirteen actual screen signatures. -/
def marks : Tag → Nat := ![22,111,127,255,511,511,4095,4095,494,510,111,511,4095]

def runs : Tag → Nat := ![63,127,127,255,511,511,4095,4095,494,510,127,511,4095]

theorem flags : ∀ j : Tag, FlagNames j (marks j) (runs j) := by decide +kernel

end Seven.GateCore.CycleProbe
