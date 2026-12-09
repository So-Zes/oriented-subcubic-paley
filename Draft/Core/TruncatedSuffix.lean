module

public import Draft.Core.TruncatedContacts
public import Draft.Core.FixedRunReading
public import Draft.Core.WordSegments

@[expose] public section

/-! # Reading the fixed suffix after a truncated run opens -/

namespace Seven.PathWord.FixedRows

open PathWord

theorem read_fixed {σ : ℕ → Bool} {node : ℕ → ℕ} {ι : Type*} {good : ι → Prop} {pal : ι → ℕ → Colours}
    (body : List (ℕ × Bool)) (offset : ℕ) (t : Bool)
    (order : ∀ i (hi : i<body.length), body[i]=(node (offset+i),σ (offset+i)))
    (first : body≠[] → σ offset=(!t))
    (alternate : ∀ i, i+1<body.length → σ (offset+i+1)=!(σ (offset+i)))
    (fixed : ∀ i, i<body.length → ∃ c, ∀ g, good g → pal g (node (offset+i))=row (!(σ (offset+i))) c) :
    ∃ cs, ∀ g, good g → Reads (pal g) t body cs := by
  induction body generalizing offset t with
  | nil => exact ⟨[],fun _ _ => trivial⟩
  | cons p rest ih =>
    have sg := first (by simp)
    have atZero := order 0 (by simp)
    change p=(node offset,σ offset) at atZero
    subst p
    obtain ⟨c,palette⟩ := fixed 0 (by simp)
    have shifted (i : ℕ) : offset+(i+1)=offset+1+i := by omega
    obtain ⟨cs,reads⟩ := ih (offset+1) (!t)
      (fun i hi => by
        have eq := order (i+1) (by simpa using hi)
        change rest[i]=(node (offset+(i+1)),σ (offset+(i+1))) at eq
        rwa [shifted i] at eq)
      (fun nonempty => by
        have pos := List.length_pos_iff.2 nonempty
        have eq := alternate 0 (by simp only [List.length_cons]; omega)
        simpa only [Nat.add_zero,sg] using eq)
      (fun i hi => by
        have eq := alternate (i+1) (by simp only [List.length_cons]; omega)
        rwa [shifted i] at eq)
      (fun i hi => by
        have eq := fixed (i+1) (by simpa using hi)
        rwa [shifted i] at eq)
    refine ⟨c::cs,fun g hg => ⟨sg,?_,reads g hg⟩⟩
    rw [show pal g (node offset)=row t c by simpa only [Nat.add_zero,sg,Bool.not_not] using palette g hg]

end Seven.PathWord.FixedRows

namespace Seven.LegCut

open Finset InducedClusters PathWord MoveFamily.Choices

variable {G : ArcPin.ArcSet} {K : Finset ℕ} {u w : ℕ} {mid : List ℕ} {br : Option (ℕ × ℕ)}
    {legs : TreeLegs G K u w mid br} {girth : Girth5 G} {sel : (legs.runIndex girth).Selection}
variable {T : MoveCatalog G K (sites sel) (arms sel)} (ctx : TreeContext G K)
    {ps : List ArcPin} (C : T.family.Choices ps)
local notation "v" => atIndex sel
local notation "bond" => RouteIndex.bond G v

theorem fixed_after_cut {n : ℕ} (failure : CoreFailure n G) (S : Stmt.ObstructionTheorem) (ends : ShortAfterErase)
    {k l i : ℕ} (shape : sel.range=.truncation k l) (beyond : k < i) (_bound : i≤l)
    {xs : List ℕ} {last : ℕ} (order : xs++[last]=nodes sel) (Y : ColourChange) (f : ℕ → Colour) {t : Bool}
    (firstSign : Y.sign (bond (i-1))=t) :
    let W := Y.word (C.word (zone sel) ctx.oriented xs last)
    ∃ cs, ∀ g : ℕ → Colour, (∀ z, z ∉ C.openVariables → g z=Y.labels (f z)) →
      FixedRows.Reads (W.palette g) t (segment W.path i l) cs := by
  let W := Y.word (C.word (zone sel) ctx.oriented xs last)
  have chart := word_chart ctx C order Y
  have total := sel.truncation_extent shape
  have lens := segment_length (i:=i) W.path (chart.length.symm ▸ total.ge)
  have limit := sel.extent_le
  have turn {j : ℕ} (hi : j+1<sel.extent) : Y.sign (bond (j+1))=!(Y.sign (bond j)) := by
    rw [(full_index sel ctx).alternating ctx.oriented (i:=j) (by omega),Y.sign_not,Bool.not_not]
  apply FixedRows.read_fixed (σ:=fun j => Y.sign (bond j)) (node:=v)
    (segment W.path i l) i t (chart.order total.ge)
  · intro nonempty
    have large := List.length_pos_iff.2 nonempty
    have eq := turn (j:=i-1) (by omega)
    rw [show i-1+1=i by omega,firstSign] at eq
    exact eq
  · intro j hi
    exact turn (by omega)
  · intro j hi
    exact between_palette (T:=T) (ctx:=ctx) (C:=C) failure S ends shape (by omega) (by omega) Y f

theorem fixed_last_sign {xs : List ℕ} {last : ℕ} (order : xs++[last]=nodes sel) (Y : ColourChange)
    {i : ℕ} (short : i<sel.extent) {t : Bool} {cs : List Colour} (g : ℕ → Colour)
    (reads : let W := Y.word (C.word (zone sel) ctx.oriented xs last)
      FixedRows.Reads (W.palette g) t (segment W.path i sel.extent) cs) {κ : Type*} (U : κ → Colours) :
    (FixedRows.scan t U cs).1=Y.sign (bond (sel.extent-1)) := by
  let W := Y.word (C.word (zone sel) ctx.oriented xs last)
  let path := segment W.path i sel.extent
  have chart := word_chart ctx C order Y
  have len : path.length=sel.extent-i := segment_length W.path chart.length.ge
  let j := sel.extent-i-1
  have small : j<path.length := by dsimp [j]; omega
  have atZ : path[j]=(v (i+j),Y.sign (bond (i+j))) := chart.order le_rfl j small
  have lastEq := FixedRows.scan_side (xs:=path) reads U (v 0)
  have jEq : ((v 0,t)::path).length-1=j+1 := by simp only [List.length_cons]; dsimp [j]; omega
  have valid : ((v 0,t)::path).length-1 < ((v 0,t)::path).length := by simp
  have indexEq := getElem_congr (rfl : (v 0,t)::path = (v 0,t)::path) jEq valid
  rw [List.getLast_eq_getElem,indexEq,List.getElem_cons_succ,atZ,show i+j=sel.extent-1 by dsimp [j]; omega] at lastEq
  exact lastEq

end Seven.LegCut
