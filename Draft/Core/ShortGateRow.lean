module

public import Draft.Core.GateRows
public import Draft.Core.GateRequestIndex

@[expose] public section

/-! # One directed request between neighbours of adjacent gate vertices

The two outer vertices have different names by girth. The arc cannot already
be present in the opposite direction, so the request and no inequalities
supply the row required by the induction.
-/

namespace Seven.MoveFamily

open Finset

variable {G : ArcPin.ArcSet} {K X : Finset ℕ} (F : MoveFamily G K X) (o : Oriented G)
  (clean : NoGoodRun G K) (C : ArcPin.ArcSet)

theorem GateRow.adjacent {a b u v : ℕ} (girth : Girth5 G)
    (ua : Nb G u a) (uv : Nb G u v) (vb : Nb G v b)
    (uIn : u ∈ F.gateCut o clean C) (vIn : v ∈ F.gateCut o clean C)
    (aOut : a ∈ F.gateLabels o clean C) (bOut : b ∈ F.gateLabels o clean C)
    (table : (F.gateShape o clean C).Certificate {(a,b)} ∅) :
    F.GateRow o clean C := by
  have ne : a≠b := fun eq => girth.three _ _ _ uv vb (eq ▸ ua)
  refine .short {(a,b)} ∅ ⟨by simp,by simpa using card_pos.2 (show (F.gateCut o clean C).Nonempty from ⟨u,uIn⟩),?_,?_,?_⟩ ?_ table
  · simp [SeparatePorts]
  · simpa using ne
  · simpa [portPair,insert_subset_iff] using And.intro aOut bOut
  · intro e he
    obtain rfl : e=(a,b) := mem_singleton.1 he
    exact Or.inr ⟨u,uIn,v,vIn,ua.symm,uv,vb⟩

end Seven.MoveFamily

namespace Seven.GateTable

/-- Turn a checked short request, together with the physical rule placement
and the selected sign vector, into the actual gate certificate. -/
theorem requested_row {T : GateShape} {ks : List Kind} {rs : List Rule} {words bad : List ℕ}
    {signs : ℕ} {a b : Port} (N : Names)
    (listing : ∀ p ∈ T.pieces, ∃ r ∈ rs, Matches T.core N p r) (tags : rs.all (Rule.tagged ks) = true)
    (table : coverage (radices ks) rs words ||| exceptions bad = Slice.ones (radices ks))
    (pa : a.Proper ks) (pb : b.Proper ks) (checked : shortCheck ks bad signs a b = true)
    (known : ∀ j < ks.length, ks[j]? ≠ some .run → signs.testBit j = N.toward j) :
    T.Certificate {(a.name N,b.name N)} ∅ := by
  apply physical_row N listing tags table
  intro f directed _
  exact short_clear pa pb checked N known f (qmap_singleton.1 directed)

/-- When none of the outstanding indices has the physical sign pattern, any
assignment of the remaining boundary labels extends. -/
theorem unsigned_row {T : GateShape} {ks : List Kind} {rs : List Rule} {words bad : List ℕ}
    {signs : ℕ} (N : Names) (listing : ∀ p ∈ T.pieces, ∃ r ∈ rs, Matches T.core N p r)
    (tags : rs.all (Rule.tagged ks) = true)
    (table : coverage (radices ks) rs words ||| exceptions bad = Slice.ones (radices ks))
    (absent : bad.all (fun i => !(signatureFits ks signs i)) = true)
    (known : ∀ j < ks.length, ks[j]? ≠ some .run → signs.testBit j = N.toward j) :
    T.Certificate ∅ ∅ := by
  apply physical_row N listing tags table
  intro f _ _ member
  have h := List.all_eq_true.1 absent _ member
  simp [fits_signature (N.normal f) known] at h

end Seven.GateTable
