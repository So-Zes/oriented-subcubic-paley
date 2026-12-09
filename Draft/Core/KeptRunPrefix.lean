module

public import Draft.Core.TruncatedContacts
public import Draft.Core.PairedPrefix
public import Draft.Core.DrawCovariance

@[expose] public section

/-! # Restoring the first completed run while preserving the other open arm -/

variable {scalarRows : Seven.OneOpen.State → ℕ}

namespace Seven.LegCut

open Finset InducedClusters PathWord MoveFamily.Choices

variable {G : ArcPin.ArcSet} {K : Finset ℕ} {u w : ℕ} {mid : List ℕ} {br : Option (ℕ × ℕ)}
    {legs : TreeLegs G K u w mid br} {girth : Girth5 G} {sel : (legs.runIndex girth).Selection}
variable (T : MoveCatalog G K (sites sel) (arms sel)) (ctx : TreeContext G K) (d : Subcubic G)
    (clean : NoGoodRun G K) (hK : K ⊆ supp G) (oH : Oriented T.family.graph) (dH : Subcubic T.family.graph)
    (same : SameSupport T.family.graph) {ps : List ArcPin} (C : T.family.Choices ps)
local notation "v" => atIndex sel
local notation "V" => sites sel
local notation "R" => reduction T ctx d clean hK oH dH same
local notation "bond" => RouteIndex.bond G v

theorem keep_leaf_arm [OneOpen.Tables scalarRows] [TwoOpen.Tables scalarRows] (ok : (R).Admissible ps) {j a : ℕ} (positive : 0 < j) (hi : j < sel.extent) {m : LegMove}
    (open' : m ∈ C.openRuns) (F : RunView G C.conditions V C.openVariables (v 0) (v j) m)
    (active : a ∈ C.openVariables) (apart : a ∉ m.arms) (contact : Nb G a (v 0))
    (regular : ∀ i, 0 < i → i < j → sel.range.BeforeRun i ∧ ∀ z, Interior G V (v i) z → z ∉ C.openVariables)
    {xs : List ℕ} {last : ℕ} (order : xs++[last]=nodes sel)
    (Y : ColourChange) (f : ℕ → Colour) (req : QMap C.conditions f) (straight : Y.sign (dir G a (v 0))=true) :
    let W := C.word (zone sel) ctx.oriented xs last
    ∃ U, OneOpen.Covered true false U ∧ Y.sign (bond j)=true ∧
      (Y.word W).IndexedDraw (Y.labels ∘ f) m.arms (Y.graph (chainLinks m)) (j+1) a U := by
  let c := Y.labels (f F.left)
  let r := Y.labels (f F.right)
  let X := ColourChange.ofAut (ShortRun.affine c) (ShortRun.charts.1 c)
  let Z := Y.compose X
  let W := C.word (zone sel) ctx.oriented xs last
  have signs (s : Bool) : Z.sign s=Y.sign s := by
    cases e : Y.flip <;> simp [Z,X,ColourChange.compose,ColourChange.ofAut,ColourChange.sign,e]
  have within {z : ℕ} (hz : z ∈ m.arms) : z ∈ C.openVariables :=
    C.unconverted T (mem_filter.1 open').1 (mem_filter.1 open').2.1 (mem_filter.1 open').2.2 hz
  have outside {z : ℕ} (hz : z ∈ C.openVariables) : z ∉ V :=
    fun hv => (zone sel).outside _ (mem_sdiff.1 hz).1 ((zone sel).sites hv)
  have first := within F.members.1
  have second := within F.members.2
  have adiff : a≠F.first := fun h => apart (h.symm ▸ F.members.1)
  have sameType := (endpoint_types sel ctx (extent_pos sel) (outside active) (outside first)).1 contact F.frame.left.nb
  have forward : Y.sign F.sense=true := by rw [F.frame.left.eq_dir ctx.oriented,←sameType,straight]
  have zForward : Z.sign F.sense=true := (signs _).trans forward
  obtain ⟨U,p,live,read⟩ := paired_prefix T ctx d clean hK oH dH same C ok order Z f req positive hi.le c adiff
    active first contact F.frame.left.nb ((signs _).trans straight)
    (by rw [←F.frame.left.eq_dir ctx.oriented,zForward]) regular
  have tail : Z.sign (dir G F.last (v j))=false := by
    rw [←F.frame.right.eq_dir ctx.oriented,Z.sign_not,zForward,Bool.not_true]
  obtain ⟨opposite,previous⟩ := internal_signs sel ctx positive hi F.frame.right.nb
  have prev : Z.sign (bond (j-1))=false := (congrArg Z.sign (previous.trans opposite.symm)).trans tail
  have outgoing : Z.sign (bond j)=true := by
    have e := congrArg Z.sign opposite
    rw [tail,Z.sign_not] at e
    exact (Bool.not_inj (x:=true) e).symm
  have shore : paley r c := by
    have e : incident (Y.sign F.sense) r c := (Y.law ..).2 (req.sarc F.frame.shore)
    rw [forward,incident_true] at e
    exact e
  have ext := interior_with_open (T:=T) (ctx:=ctx) (C:=C) positive hi second F.frame.right.nb
  have free : F.last ∉ C.arms := fun h => (mem_sdiff.1 second).2 (mem_union_left _ h)
  rw [prev] at live
  refine ⟨ShortRun.survivors c r U,ShortRun.covered live shore,(signs _).symm.trans outgoing,?_⟩
  intro k y hy base outer fixedA
  obtain ⟨slot,w',b,atW,long,ab,br',wb,wy⟩ := ShortRun.read hy
  let g (z : ℕ) := if z=F.first then ShortRun.shortColour c slot else if z=F.last then b else X.labels (base z)
  have gA : g F.first=ShortRun.shortColour c slot := by simp [g]
  have gB : g F.last=b := by simp [g,F.frame.apart.symm]
  have untouched (z : ℕ) (hz : z ∉ m.arms) : g z=X.labels (base z) := by
    have no {w : ℕ} (h : w ∈ m.arms) : z≠w := fun eq => hz (eq.symm ▸ h)
    simp only [g,ite_eq_right (no F.members.1),ite_eq_right (no F.members.2)]
  have agrees (z : ℕ) (hz : z ∉ C.openVariables) : g z=Z.labels (f z) :=
    (untouched z (fun h => hz (within h))).trans (congrArg X.labels (outer z hz))
  have gLong : g a=ShortRun.longColour c slot := (untouched a apart).trans ((congrArg X.labels fixedA).trans long.symm)
  let original := Z.labels.symm ∘ g
  have orig : Z.labels ∘ original=g := by funext z; exact Z.labels.apply_symm_apply _
  have links : QMap (chainLinks m) original := by
    apply F.frame.links
    all_goals apply Z.read_incident; rw [zForward,incident_true]
    · rw [agrees _ F.leftOut,gA]
      exact ShortRun.charts.2.2.2.2.2 c slot
    · simpa only [gA,gB] using ab
    · rw [gB,agrees _ F.rightOut]
      change paley b (ShortRun.affine c r)
      exact br'
  have keeps (z : ℕ) (hz : z ∉ m.arms) : (Y.labels ∘ original) z=base z := by
    apply X.labels.injective
    exact (congrFun orig z).trans (untouched z hz)
  refine ⟨Y.labels ∘ original,keeps,(Y.qmap _ _).2 links,?_⟩
  have global : ShortRun.affine c y ∈ OpenWord.front ((Z.word W).palette g) (segment (Z.word W).path 0 (j+1)) univ := by
    have chart := word_chart ctx C order Z
    rw [←segment_join (Z.word W).path (Nat.zero_le j) (Nat.le_succ j),OpenWord.front_append,
      chart.head (Nat.lt_succ_self j) (by omega),show segment (Z.word W).path (j+1) (j+1)=[] by simp [PathWord.segment]]
    change ShortRun.affine c y ∈ spread (Z.sign (bond j))
      (OpenWord.front ((Z.word W).palette g) (segment (Z.word W).path 0 j) univ ∩ (Z.word W).palette g (v j))
    rw [outgoing,C.changed_inner (zone sel) ctx.oriented Z f g agrees ext]
    simp only [MoveFamily.Choices.changedContact,ite_eq_right free,tail,gB]
    exact mem_spread.2 ⟨w',mem_inter.2 ⟨read g agrees slot gLong gA atW,mem_row.2 (incident_false.2 wb)⟩,wy⟩
  let x := Y.labels.symm y
  have yx : Y.labels x=y := Y.labels.apply_symm_apply _
  have zx : Z.labels x=ShortRun.affine c y := congrArg X.labels yx
  have raw := (OpenWord.prefix_change Z W original (j+1) x).1 (by rwa [orig,zx])
  exact yx ▸ (OpenWord.prefix_change Y W original (j+1) x).2 raw

end Seven.LegCut
