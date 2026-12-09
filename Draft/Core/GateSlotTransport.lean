module

public import Draft.Core.GateG1Renaming
public import Draft.Core.GateWordOutside

@[expose] public section

/-!
# Renumbering the exceptional words of a signed gate

The first exterior colour in the source numbering need not be the first
one in the target numbering. Subtract it when querying the source table.
To transport an exception, restore the port order and subtract the new
first exterior colour again.
-/

namespace Seven.GateTable.GateRenaming

def targetOutside (N : GateRenaming) (S : Outside) : Outside :=
  ⟨fun j => S.toward (N.slots.getD j 0),fun j => S.first (N.slots.getD j 0),
    fun j => S.last (N.slots.getD j 0)⟩

def respects (N : GateRenaming) (src dst : List Kind) : Bool :=
  decide (0 < dst.length) && (List.range dst.length).all fun j =>
    let k := N.slots.getD j 0
    decide (k < src.length ∧ (src[k]?=some .run ↔ dst[j]?=some .run) ∧ N.inverse.getD k 0=j)

def sourceNormal (N : GateRenaming) (O : Outside) : Outside :=
  GateStar.shifted (N.sourceOutside O) ((N.sourceOutside O).first 0)

def wordBack (N : GateRenaming) (src dst : List Kind) (word : ℕ) : ℕ :=
  let S := N.targetOutside (readOutside src word)
  Slice.enc (radices dst) (digits dst (GateStar.shifted S (S.first 0)))

theorem wordBack_source {N : GateRenaming} {src dst : List Kind} (order : N.respects src dst=true)
    (O : Outside) (zero : O.first 0=0) :
    N.wordBack src dst (Slice.enc (radices src) (digits src (N.sourceNormal O)))=
      Slice.enc (radices dst) (digits dst O) := by
  obtain ⟨head,all⟩ := Bool.and_eq_true_iff.1 order
  have first : 0 < dst.length := of_decide_eq_true head
  let carry := (N.sourceOutside O).first 0
  let S := N.sourceNormal O
  let restored := readOutside src (Slice.enc (radices src) (digits src S))
  have norm : S.first 0=0 := by simp [S,sourceNormal,GateStar.shifted]
  have agrees : restored.Agrees src S := readOutside_agrees src S norm
  have entry (j : ℕ) (hj : j < dst.length) :
      N.slots.getD j 0 < src.length ∧ (src[N.slots.getD j 0]?=some .run ↔ dst[j]?=some .run) ∧
      N.inverse.getD (N.slots.getD j 0) 0=j :=
    of_decide_eq_true (List.all_eq_true.1 all j (List.mem_range.2 hj))
  have firstEq (j : ℕ) (hj : j < dst.length) : (N.targetOutside restored).first j=O.first j-carry := by
    obtain ⟨inside,_,back⟩ := entry j hj
    change restored.first (N.slots.getD j 0)=_
    rw [agrees.first _ inside]
    change O.first (N.inverse.getD (N.slots.getD j 0) 0)-carry=_
    rw [back]
  have anchor : (N.targetOutside restored).first 0= -carry := by rw [firstEq 0 first,zero,zero_sub]
  apply Outside.Agrees.encoded
  change (GateStar.shifted (N.targetOutside restored) ((N.targetOutside restored).first 0)).Agrees dst O
  constructor
  · intro j hj
    change (N.targetOutside restored).first j-(N.targetOutside restored).first 0=O.first j
    rw [firstEq j hj,anchor,sub_neg_eq_add,sub_add_cancel]
  · intro j run
    obtain ⟨hj,_⟩ := List.getElem?_eq_some_iff.1 run
    obtain ⟨_,same,back⟩ := entry j hj
    change restored.last (N.slots.getD j 0)-(N.targetOutside restored).first 0=O.last j
    rw [agrees.last _ (same.2 run),anchor]
    change (O.last (N.inverse.getD (N.slots.getD j 0) 0)-carry)- -carry=O.last j
    rw [back,sub_neg_eq_add,sub_add_cancel]
  · intro j hj single
    obtain ⟨inside,same,back⟩ := entry j hj
    change restored.toward (N.slots.getD j 0)=O.toward j
    rw [agrees.toward _ inside (fun h => single (same.1 h))]
    change O.toward (N.inverse.getD (N.slots.getD j 0) 0)=_
    rw [back]

/-- A target's existing request table can keep its own index list. Only
the images of the source's actual exceptional indices need comparison. -/
theorem covered {ks kt : List Kind} {src dst : List Rule} {firstBad lastBad : List ℕ}
    (N : GateRenaming) (cover : Covers ks src firstBad) (valid : N.valid src dst=true)
    (order : N.respects ks kt=true)
    (checked : ∀ w ∈ firstBad, N.wordBack ks kt w ∈ lastBad) :
    Covers kt dst lastBad := by
  intro O zero clear
  let U := N.sourceOutside O
  let S := N.sourceNormal O
  have atZero : S.first 0=0 := by simp [S,sourceNormal,GateStar.shifted]
  have away : Slice.enc (radices ks) (digits ks S) ∉ firstBad := by
    intro bad; apply clear
    rw [←N.wordBack_source order O zero]
    exact checked _ bad
  obtain ⟨g,original⟩ := cover S atZero away
  let f (v : ℕ) := g v+U.first 0
  have paint (r : Rule) (hr : r ∈ src) : r.Fits f U := GateStar.shift_fit (original r hr)
  refine ⟨fun i => f (N.vertices.getD i 0),?_⟩
  intro r hr
  obtain ⟨found,back⟩ := Bool.and_eq_true_iff.1 (List.all_eq_true.1 valid r hr)
  exact N.restore back (paint _ (of_decide_eq_true found))

end Seven.GateTable.GateRenaming
