module

public import Draft.Core.OneOpenPath
public import Draft.Core.PhysicalPrefix
public import Draft.Core.TruncatedSuffix

@[expose] public section

/-! # Joining a six-colour prefix to the fixed end of the distinguished run -/

variable {fixedRows : Bool → Seven.OneOpen.Front → Prop}

namespace Seven.PathWord.OpenWord

open Finset

/-- Completed earlier runs may choose their own private labels after the
colour at the cut and the two labels of the distinguished run are specified. -/
def RunSeed (W : OpenWord) (f : ℕ → Colour) (k a b : ℕ) (r : Colour) : Prop :=
  ∃ U : Colours, 6≤U.card ∧ ∀ j z x, paley (OneOpen.arm j) z → paley z r → x ∈ U →
    ∃ g : ℕ → Colour, (∀ p, p ∉ W.openArms → g p=f p) ∧ g a=OneOpen.arm j ∧ g b=z ∧
      QMap W.links g ∧ x ∈ front (W.palette g) (segment W.path 0 k) univ

end Seven.PathWord.OpenWord

namespace Seven.LegCut

open Finset InducedClusters PathWord MoveFamily.Choices

variable {G : ArcPin.ArcSet} {K : Finset ℕ} {u w : ℕ} {mid : List ℕ} {br : Option (ℕ × ℕ)}
    {legs : TreeLegs G K u w mid br} {girth : Girth5 G} {sel : (legs.runIndex girth).Selection}
variable (T : MoveCatalog G K (sites sel) (arms sel)) (ctx : TreeContext G K) (d : Subcubic G)
    (clean : NoGoodRun G K) (hK : K ⊆ supp G) (oH : Oriented T.family.graph) (dH : Subcubic T.family.graph)
    (same : SameSupport T.family.graph) {ps : List ArcPin} (C : T.family.Choices ps)
local notation "v" => atIndex sel
local notation "V" => sites sel
local notation "bond" => RouteIndex.bond G v
local notation "R" => reduction T ctx d clean hK oH dH same

theorem truncated_finish [OneOpen.Truncated.EndRows fixedRows] (ok : (R).Admissible ps) {n : ℕ} (failure : CoreFailure n G)
    (S : Stmt.ObstructionTheorem) (ends : ShortAfterErase) {k l a b q r : ℕ} {s : Bool}
    (shape : sel.range=.truncation k l) (gap : k+2≤l) (aOpen : a ∈ C.openVariables) (bOpen : b ∈ C.openVariables)
    (left : SArc G s a (v k)) (right : SArc G (!s) b (v l)) (shore : SArc C.conditions s r q)
    (lastFixed : ∀ p, p≠b → Nb G p (v l) → p ∉ C.openVariables)
    {xs : List ℕ} {last : ℕ} (order : xs++[last]=nodes sel)
    (seed : ∀ (f : ℕ → Colour), QMap C.conditions f → ∀ Y : ColourChange, Y.labels (f q)=0 → Y.sign s=true →
      (Y.word (C.word (zone sel) ctx.oriented xs last)).RunSeed (Y.labels ∘ f) k a b (Y.labels (f r))) :
    (C.word (zone sel) ctx.oriented xs last).FrontCertificate := by
  have positive := (sel.anchor_start shape).1
  have length := sel.truncation_extent shape
  have room : k<sel.extent := by omega
  have inner := interior_with_open (T:=T) (ctx:=ctx) (C:=C) positive room aOpen left.nb
  have unmarked : a ∉ C.arms := fun h => (mem_sdiff.1 aOpen).2 (mem_union_left _ h)
  obtain ⟨p,apart,touch,_,atLast⟩ := terminal_contacts T ctx d clean hK oH dH same C ok shape bOpen right.nb
  have pOff := lastFixed p apart touch
  apply OpenWord.certificate_of_normalized
  intro f required
  obtain ⟨Y,zero,straight⟩ := ColourChange.start_normalization (f q) s
  let W := Y.word (C.word (zone sel) ctx.oriented xs last)
  have chart := word_chart ctx C order Y
  have rq : paley (Y.labels (f r)) 0 := by
    have arc : incident (Y.sign s) (Y.labels (f r)) (Y.labels (f q)) :=
      (Y.law s (f r) (f q)).2 (required.sarc shore)
    simpa only [straight,zero,incident_true] using arc
  have armSign := (internal_signs sel ctx positive room left.nb).1
  have start : Y.sign (bond k)=false := by
    have flip := congrArg Y.sign (left.eq_dir ctx.oriented |>.trans armSign)
    rw [straight,Y.sign_not] at flip
    exact (Bool.not_inj (x:=false) flip).symm
  have next : Y.sign (bond (k+1))=true := by
    have lim := sel.extent_le
    have turn := congrArg Y.sign ((full_index sel ctx).alternating ctx.oriented (i:=k) (by omega))
    rw [start,Y.sign_not] at turn
    exact (Bool.not_inj (x:=true) turn).symm
  obtain ⟨x,firstFixed⟩ := between_palette (T:=T) (ctx:=ctx) (C:=C) (xs:=xs) (last:=last)
    failure S ends shape (i:=k+1) (by omega) (by omega) Y f
  obtain ⟨cs,words⟩ := fixed_after_cut ctx C failure S ends shape (i:=k+2) (by omega) gap order Y f (by simpa using next)
  obtain ⟨U,six,supply⟩ := seed f required Y zero straight
  obtain ⟨j,y,B,atY,ab,br',yb,yp⟩ := OneOpen.Truncated.EndRows.terminal six x cs rq (Y.labels (f p))
  obtain ⟨t,atT,fromT⟩ := OneOpen.Truncated.initial_origin U x cs j y atY
  obtain ⟨g,keep,gA,gB,links,atCut⟩ := supply j B t ab br' atT
  have keep' : ∀ z, z ∉ C.openVariables → g z=Y.labels (f z) := keep
  have atStart : W.palette g (v k)=row true (OneOpen.arm j) := by
    rw [C.changed_inner (zone sel) ctx.oriented Y f g keep' inner]
    simp only [MoveFamily.Choices.changedContact,ite_eq_right unmarked,←left.eq_dir ctx.oriented,straight,gA]
  have atNext : W.palette g (v (k+1))=row false x := by simpa only [next,Bool.not_true] using firstFixed g keep'
  have ready : OneOpen.Truncated.initial {t} x j ⊆
      OpenWord.front (W.palette g) (segment W.path 0 (k+2)) univ := by
    rw [←segment_join W.path (Nat.zero_le k) (by omega : k≤k+2),OpenWord.front_append,
      chart.head (by omega : k<k+2) (by omega),chart.head (by omega : k+1<k+2) (by omega)]
    have empty : segment W.path (k+1+1) (k+2)=[] := by simp [PathWord.segment]
    rw [empty]
    change _ ⊆ spread (Y.sign (bond (k+1))) (spread (Y.sign (bond k))
      (OpenWord.front (W.palette g) (segment W.path 0 k) univ ∩ W.palette g (v k)) ∩ W.palette g (v (k+1)))
    rw [atStart,atNext,start,next]
    intro z hz
    obtain ⟨w,both,wz⟩ := mem_spread.1 hz
    obtain ⟨early,wx⟩ := mem_inter.1 both
    obtain ⟨t',seen,tw⟩ := mem_spread.1 early
    obtain ⟨rowT,single⟩ := mem_inter.1 seen
    have eq : t'=t := mem_singleton.1 single
    exact mem_spread.2 ⟨w,mem_inter.2 ⟨mem_spread.2 ⟨t,mem_inter.2 ⟨atCut,eq ▸ rowT⟩,eq ▸ tw⟩,wx⟩,wz⟩
  have reaches := FixedRows.propagate (words g keep') (OneOpen.Truncated.initial {t} x) j _ ready fromT
  have allPath : segment W.path 0 l=W.path := by rw [←length,←chart.length,segment_all]
  have pathHit : y ∈ OpenWord.front (W.palette g) W.path univ := by
    rw [←allPath,←segment_join W.path (Nat.zero_le (k+2)) gap,OpenWord.front_append]
    exact reaches
  have final : y ∈ W.palette g last := by
    rw [chart.finish,length,atLast Y f g xs last keep',←right.eq_dir ctx.oriented,Y.sign_not,straight,Bool.not_true,gB,keep' p pOff]
    exact mem_inter.2 ⟨mem_row.2 (incident_false.2 yb),mem_row.2 (incident_false.2 yp)⟩
  exact ⟨Y,g,keep,links,y,mem_inter.2 ⟨pathHit,final⟩⟩

end Seven.LegCut
