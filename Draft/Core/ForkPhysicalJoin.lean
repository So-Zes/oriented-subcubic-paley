module

public import Draft.Core.ForkBands
public import Draft.Core.ReverseWordData
public import Draft.Core.WordHalves
public import Draft.Core.WordIntervals
public import Draft.Core.WordLinkCover

@[expose] public section

/-! # Combining two independently restored runs of private arms at a common branch colour -/

namespace Seven.LegCut

open Finset PathWord

variable {G : ArcPin.ArcSet} {K : Finset ℕ} {u w : ℕ} {mid : List ℕ} {br : Option (ℕ × ℕ)}
    {legs : TreeLegs G K u w mid br} {girth : Girth5 G} {sel : (legs.runIndex girth).Selection}
variable (T : MoveCatalog G K (sites sel) (arms sel)) (ctx : TreeContext G K) (d : Subcubic G)
    (clean : NoGoodRun G K) {ps : List ArcPin} (C : T.family.Choices ps)

local notation "v" => atIndex sel
local notation "V" => sites sel
local notation "L" => leftRuns (T:=T) C
local notation "R" => rightRuns (T:=T) C

include d clean in
theorem restore_fork {D b : ℕ} (range : sel.range=.fork D b) {xs : List ℕ} {last : ℕ} (order : xs++[last]=nodes sel)
    (f base : ℕ → Colour) (x : Colour) (fixed : ∀ z, z ∉ C.openVariables → base z=f z)
    (middle : ∀ g : ℕ → Colour, (∀ z, z ∉ C.openVariables → g z=f z) → x ∈ (C.word (zone sel) ctx.oriented xs last).palette g (v b))
    (left : let W := C.word (zone sel) ctx.oriented xs last
      HalfDraw W.palette (segment W.path 0 b) (L b) base x)
    (right : let W := C.word (zone sel) ctx.oriented xs last
      ∀ g : ℕ → Colour, (∀ z, z ∉ earlyArms (L b) → g z=base z) → (∀ z, z ∉ C.openVariables → g z=f z) →
        HalfDraw W.palette (OpenWord.backward last (segment W.path b W.path.length)) (R b) g x)
    (persistent : ∀ g : ℕ → Colour, (∀ z, z ∉ earlyArms (L b)∪earlyArms (R b) → g z=base z) →
      (∀ m ∈ C.openRuns, Spans sel m → QMap (chainLinks m) g) ∧
      (∀ a ∈ C.sharedVariables, ∃ i ∈ V, ∃ j ∈ V, ∃ q s,
        Star G a i j q ∧ SArc G s a q ∧ incident s (g a) (g q))) :
    let W := C.word (zone sel) ctx.oriented xs last
    ∃ g : ℕ → Colour, (∀ z, z ∉ C.openVariables → g z=f z) ∧ QMap W.links g ∧
      (OpenWord.front (W.palette g) W.path univ ∩ W.palette g last).Nonempty := by
  let W := C.word (zone sel) ctx.oriented xs last
  have first : L b ⊆ C.openRuns := filter_subset ..
  have lastRuns : R b ⊆ C.openRuns := filter_subset ..
  have inL := early_in T C first
  have inR := early_in T C lastRuns
  obtain ⟨l,stays,arcsL,reachL⟩ := left
  have leftOutside (z : ℕ) (hz : z ∉ C.openVariables) : l z=f z := (stays z (fun h => hz (inL h))).trans (fixed z hz)
  obtain ⟨g,unchanged,arcsR,reachR⟩ := right l stays leftOutside
  have exterior (z : ℕ) (hz : z ∉ C.openVariables) : g z=f z := (unchanged z (fun h => hz (inR h))).trans (leftOutside z hz)
  obtain ⟨long,shared⟩ := persistent g (fun z hz =>
    (unchanged z (fun h => hz (mem_union_right _ h))).trans (stays z (fun h => hz (mem_union_left _ h))))
  have still := band_links_stable T C first lastRuns (band_disjoint T C b) unchanged arcsL
  refine ⟨g,exterior,C.mixed_links (zone sel) ctx.oriented g (fun m hm => ?_) shared,?_⟩
  · rcases local_run_cases T ctx d clean C range hm with start | finish | span
    · exact fun e he => still e (mem_biUnion.2 ⟨m,start,he⟩)
    · exact fun e he => arcsR e (mem_biUnion.2 ⟨m,finish,he⟩)
    · exact long m hm span
  have extent := fork_extent range
  obtain ⟨_,_,bound,_⟩ := fork_indices range
  have sizes := congrArg List.length order
  rw [List.length_append,List.length_singleton,nodes_length] at sizes
  have pathLen : W.path.length=sel.extent := by change (signedPath G last xs).length=_; rw [signed_length]; omega
  have atI (i : ℕ) (hi : i<W.path.length) : W.path[i]=(v i,RouteIndex.bond G v i) :=
    word_bond sel order (show i<xs.length by omega)
  have stable : x ∈ OpenWord.front (W.palette g) (segment W.path 0 b) univ := by
    apply OpenWord.front_mono (U:=univ) _ (Subset.rfl) reachL
    intro pair hp
    obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.1 hp
    have hj' := hj
    rw [segment_length W.path (by omega),Nat.sub_zero] at hj'
    rw [segment_entry W.path (by omega) hj,atI]
    change W.palette l (v (0+j)) ⊆ W.palette g (v (0+j))
    rw [Nat.zero_add,C.palette_local (zone sel) ctx.oriented (g:=g) inR unchanged (entry_inside sel (by omega))
      (fun a ha => short_prefix_clear T ctx d clean C (z:=a) b hj' (by omega) ha)]
  have brName : nextName last (segment W.path b W.path.length)=v b := by
    rw [segment_head W.path (by omega : b<W.path.length) le_rfl,atI]
    rfl
  have result := OpenWord.join_halves last (W.palette g) (segment W.path 0 b) (segment W.path b W.path.length)
    stable (brName.symm ▸ middle g exterior) reachR
  rw [segment_join W.path (Nat.zero_le _) (by omega),segment_all] at result
  exact result

end Seven.LegCut
