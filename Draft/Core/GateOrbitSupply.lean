module

public import Draft.Core.GateRankedSpan
public import Draft.Core.GateScale
public import Draft.Core.GateChunkCover

@[expose] public section

/-! # Restoring every boundary from one of three scalar-equivalent prefixes -/

namespace Seven.GateTable

def LeastPrefix (ks : List Kind) (w : ℕ) : Prop :=
  w ≤ doubleCode ks w ∧ w ≤ doubleCode ks (doubleCode ks w)

instance (ks : List Kind) (w : ℕ) : Decidable (LeastPrefix ks w) :=
  inferInstanceAs (Decidable (w ≤ doubleCode ks w ∧ w ≤ doubleCode ks (doubleCode ks w)))

def prefixRepresentatives (ks : List Kind) : List ℕ :=
  (List.range (Slice.size (radices ks))).filter fun w => decide (LeastPrefix ks w)

theorem Outside.least_choice (O : Outside) (ks : List Kind) :
    LeastPrefix ks (O.word ks) ∨ LeastPrefix ks (O.doubled.word ks) ∨ LeastPrefix ks (O.doubled.doubled.word ks) := by
  simp only [LeastPrefix,Outside.double_code,Outside.doubled_three]
  omega

end Seven.GateTable

namespace Seven.GateBits

open GateTable

/-- Only a least prefix in its scalar orbit needs centre-word witnesses.
Every exceptional input transforms with the same multiplier. -/
theorem ModeRow.orbit_covers {m : PrintModel} {row : ModeRow} {ks pre : List Kind} {rs : List Rule} {ids : Array ℕ}
    (kinds : (m.layout row.code).cells.map Cell.kind=ks)
    (listed : ∀ r ∈ rs, r ∈ rules (m.layout row.code).direct (m.layout row.code).cells)
    (bound : row.cut ≤ (m.layout row.code).cells.length)
    (prefixKinds : ((m.layout row.code).cells.take row.cut).map Cell.kind=pre)
    (all : prefixRepresentatives pre=ids.toList) (supply : row.Ranked m ids 0 ids.size) :
    Covers ks rs (signedOrbit ks row.bad) := by
  intro O zero clear
  let cs := (m.layout row.code).cells
  let painted (V : Outside) : Prop := ∃ c : ℕ → Fin 7, ∀ r ∈ rs, r.Fits c V
  have transform {V : Outside} (done : painted V) : painted V.doubled := by
    obtain ⟨c,fit⟩ := done
    exact ⟨fun i => doubleColor (c i),fun r hr => Rule.double_fit (fit r hr)⟩
  have least (V : Outside) (norm : V.first 0=0) (away : V.word ks ∉ row.bad)
      (smallest : LeastPrefix pre (V.word pre)) : painted V := by
    have inside : V.word pre ∈ ids.toList := by
      rw [←all]
      exact List.mem_filter.2 ⟨List.mem_range.2 (Slice.enc_lt (digits_ok pre V)),decide_eq_true smallest⟩
    obtain ⟨j,hj,eq⟩ := Array.mem_iff_getElem.1 (Array.mem_toList_iff.1 inside)
    obtain ⟨b,name,valid⟩ := supply j (Nat.zero_le _) hj
    have idx : index none V 0 (cs.take row.cut)=V.word pre := by rw [whole_index,prefixKinds]
    have num : b.number=index none V 0 (cs.take row.cut) :=
      name.trans ((getElem!_pos ids j hj).trans (eq.trans idx.symm))
    obtain ⟨c,old,ports⟩ := chunk_solution valid V norm (aligned_none V 0 cs)
      (by rw [whole_index,kinds]; exact away) bound num
    exact ⟨c,rule_colours listed old ports⟩
  have different := Outside.orbit_clear clear
  have zero1 : O.doubled.first 0=0 := by simp [Outside.doubled,doubleColor,zero]
  have zero2 : O.doubled.doubled.first 0=0 := by simp [Outside.doubled,doubleColor,zero]
  rcases O.least_choice pre with first | second | third
  · exact least O zero different.1 first
  · simpa only [Outside.doubled_three] using transform (transform (least _ zero1 different.2.1 second))
  · simpa only [Outside.doubled_three] using transform (least _ zero2 different.2.2 third)

end Seven.GateBits
