module

public import Draft.Core.GatePackedModel
public import Draft.Core.GateTritReading

@[expose] public section

/-! # Recovering the ternary word of the physically printed edge modes -/

namespace Seven.GateCore

open PairTable GateTable

private theorem pack_agree {V : Type*} (xs : List V) {a b : V → Mode}
    (agree : ∀ x ∈ xs, a x=b x) : pack a xs=pack b xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [pack,pack,agree x List.mem_cons_self,ih (fun y hy => agree y (List.mem_cons_of_mem _ hy))]

theorem pack_unpack {V : Type*} [DecidableEq V] (es : List V) (nd : es.Nodup) (w : ℕ)
    (bound : w < 3^es.length) : pack (unpack es w) es=w := by
  induction es generalizing w with
  | nil => simp [pack] at *; omega
  | cons e es ih =>
    obtain ⟨off,tail⟩ := List.nodup_cons.1 nd
    have left : pack (unpack (e::es) w) es=pack (unpack es (w/3)) es := by
      apply pack_agree
      intro a ha
      have diff : e≠a := fun eq => off (eq.symm ▸ ha)
      simp [unpack,diff]
    have enough : w/3 < 3^es.length := by
      rw [List.length_cons,Nat.pow_succ] at bound
      omega
    have digit : symbol (fromDigit (w%3))=w%3 := by
      have range := Nat.mod_lt w (by decide : 0 < 3)
      rcases (show w%3=0 ∨ w%3=1 ∨ w%3=2 by omega) with h | h | h <;> rw [h] <;> rfl
    have head : symbol (unpack (e::es) w e)=w%3 := by simpa [unpack] using digit
    rw [pack,head,left,ih tail _ enough]
    omega

def trits (j : Tag) (s : Edge → Mode) := (arcs j).map (symbol ∘ s)

theorem trits_small {j : Tag} {s : Edge → Mode} (v : ℕ) (mem : v ∈ trits j s) : v < 3 := by
  obtain ⟨e,_,rfl⟩ := List.mem_map.1 mem
  change symbol (s e) < 3
  cases s e <;> decide

private theorem word_pack {V : Type*} (l : List V) (s : V → Mode) :
    GateModeBits.word (l.map (symbol ∘ s))=pack s l := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons,GateModeBits.word,Function.comp_apply,ih,pack]

private theorem numbered_distinct : ∀ j : Tag, (numbers j).Nodup := by decide +kernel

theorem printed_distinct : ∀ j : Tag, (arcs j).Nodup := by decide +kernel

theorem trit_word (j : Tag) (w : Fin (3^(arcs j).length)) : GateModeBits.word (trits j (packedMode j w))=w.val := by
  have eq : trits j (packedMode j w)=(numbers j).map (symbol ∘ unpack (numbers j) w) := by
    simp [trits,numbers,List.map_map,packedMode,Function.comp_def]
  rw [eq,word_pack,pack_unpack _ (numbered_distinct j) _ (by simp [numbers])]

theorem trit_axis (j : Tag) (s : Edge → Mode) (i : ℕ) (h : i < (arcs j).length) (d : ℕ) :
    (GateModeBits.axis (arcs j).length i d).testBit (GateModeBits.word (trits j s))=
      decide (d=symbol (s (arcs j)[i])) := by
  simpa only [trits,List.length_map,List.getElem_map,Function.comp_apply] using
    GateModeBits.axis_at (xs:=trits j s) trits_small i (by simpa [trits] using h) d

end Seven.GateCore
