module

public import Draft.Core.GateCycleWitness
public import Draft.Core.GateMarkedBudget
public import Draft.Core.GateStrategies

@[expose] public section

/-! # Soundness of the bit-sliced screen for every printed elementary gate -/

namespace Seven.GateCore

open GateTable GateModeBits PairTable

theorem table_of_screen (j : Tag) (mark run : ℕ) (pairs : List (ℕ × ℕ)) (codes : List ℕ)
    (tags : FlagNames j mark run)
    (witness : pairs.all (fun r => decide ((⟨r.1,r.2⟩ : CycleProbe).Hit j))=true)
    (table : covers (arcs j).length mark run (pairs.map Prod.fst) codes=true)
    (banks : ∀ c ∈ codes, (packedStencil j c).NamedBank)
    (w : Fin (3^(arcs j).length)) (ok : RowBudget j (packedMode j w))
    (girth : Girth5 (skeleton (arcs j).toFinset (packedMode j w)))
    (sep : NoSharedPentagon (skeleton (arcs j).toFinset (packedMode j w))) : (packedStencil j w).NamedBank := by
  let s := packedMode j w
  have rank : word (trits j s)=w.val := trit_word j w
  have top : (full (arcs j).length).testBit w=true := by
    rw [←rank]
    simpa only [trits,List.length_map] using in_universe (xs:=trits j s) trits_small
  have eligible := budget_bit tags ok
  rw [trit_word] at eligible
  let excluded := join ((pairs.map Prod.fst).map (mask (arcs j).length))
  have safe : excluded.testBit w=false := by
    cases v : excluded.testBit w with
    | false => rfl
    | true =>
      obtain ⟨z,hz,live⟩ := (join_bit ..).1 v
      obtain ⟨g,hg,rfl⟩ := List.mem_map.1 hz
      obtain ⟨r,hr,rfl⟩ := List.mem_map.1 hg
      have hit : (⟨r.1,r.2⟩ : CycleProbe).Hit j := of_decide_eq_true (List.all_eq_true.1 witness r hr)
      apply (CycleProbe.excluded hit girth sep ?_).elim
      intro i
      have good : (mask (trits j s).length r.1).testBit (word (trits j s))=true := by
        rw [rank]
        simpa only [trits,List.length_map] using live
      have read := masked (xs:=trits j s) trits_small (g:=r.1) good
        i.val (by simp [trits])
      simpa only [CycleProbe.digit,required,trits,List.getElem_map,Function.comp_apply] using read
  apply banks
  by_contra absent
  have none : (records codes).testBit w=false := by
    cases h : (records codes).testBit w <;> simp_all [record_bit]
  have contrad := congrArg (fun q : ℕ => q.testBit w.val) (beq_iff_eq.1 table)
  change (budget (arcs j).length mark run &&& (full (arcs j).length ^^^ excluded) &&&
    (full (arcs j).length ^^^ records codes)).testBit w=(0 : ℕ).testBit w at contrad
  simp [Nat.testBit_and,Nat.testBit_xor,eligible,top,safe,none] at contrad

end Seven.GateCore
