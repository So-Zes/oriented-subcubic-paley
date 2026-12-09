module

public import Draft.Core.TwoRunPlacement
public import Draft.Core.SharedPhysicalWord
public import Draft.Core.SpanningPhysicalWord
public import Draft.Core.ClosedPhysicalWord

@[expose] public section

/-! # Every full unbranched selection extends the actual prescribed colouring -/

variable {scalarRows : Seven.OneOpen.State → ℕ}

namespace Seven.LegCut

open Finset PathWord InducedClusters MoveFamily.Choices

variable {G : ArcPin.ArcSet} {K : Finset ℕ} {u w : ℕ} {mid : List ℕ} {br : Option (ℕ × ℕ)}
    {legs : TreeLegs G K u w mid br} {girth : Girth5 G} {sel : (legs.runIndex girth).Selection}
variable (T : MoveCatalog G K (sites sel) (arms sel)) (ctx : TreeContext G K) (d : Subcubic G)
    (clean : NoGoodRun G K) (hK : K ⊆ supp G) (oH : Oriented T.family.graph) (dH : Subcubic T.family.graph)
    (same : SameSupport T.family.graph) {ps : List ArcPin} (C : T.family.Choices ps)
local notation "v" => atIndex sel
local notation "V" => sites sel
local notation "R" => reduction T ctx d clean hK oH dH same
local notation "Port" => RunView G C.conditions V C.openVariables (v 0) (v sel.extent)

theorem two_spanning_physical [OneOpen.Tables scalarRows] [TwoOpen.Tables scalarRows] (ok : (R).Admissible ps) (full : sel.Entire)
    {m n : LegMove} (fm : m ∈ C.openRuns) (jn : n ∈ C.openRuns) (different : m≠n)
    (fSpan : Spans sel m) (jSpan : Spans sel n) (cover : C.openVariables=m.arms∪n.arms)
    {xs : List ℕ} {last : ℕ} (order : xs++[last]=nodes sel) : (C.word (zone sel) ctx.oriented xs last).FrontCertificate := by
  obtain ⟨a,b,q,r,s,one,qOut,rOut⟩ := span_run_ports T ctx d clean C fm fSpan
  obtain ⟨a',b',q',r',s',two,qOut',rOut'⟩ := span_run_ports T ctx d clean C jn jSpan
  let F : Port m := ⟨a,b,q,r,s,one,qOut,rOut⟩
  let J : Port n := ⟨a',b',q',r',s',two,qOut',rOut'⟩
  have sep : Disjoint m.arms n.arms := disjoint_left.2 (fun {i} im jn' =>
    different (T.family.private_arms m (mem_filter.1 fm).1 n (mem_filter.1 jn).1 i im jn'))
  have off {i : ℕ} (used : i ∈ C.openVariables) : i ∉ V :=
    fun inside => (zone sel).outside _ (mem_sdiff.1 used).1 ((zone sel).sites inside)
  have activeF : a ∈ C.openVariables := by rw [cover]; exact mem_union_left _ F.members.1
  have activeJ : a' ∈ C.openVariables := by rw [cover]; exact mem_union_right _ J.members.1
  have agrees := (endpoint_types (sel:=sel) ctx (extent_pos sel) (off activeF) (off activeJ)).1
    F.frame.left.nb J.frame.left.nb
  have signs : F.sense=J.sense := (F.frame.left.eq_dir ctx.oriented).trans (agrees.trans (J.frame.left.eq_dir ctx.oriented).symm)
  have regular (i : ℕ) (lo : 0 < i) (hi : i<sel.extent) : sel.range.BeforeRun i ∧
      ∀ z, Interior G V (v i) z → z ∉ C.openVariables := by
    refine ⟨full.before _,?_⟩
    rintro z ⟨on,_,p,t,S,_,_⟩ mark
    have impossible : v i=v 0 ∨ v i=v sel.extent → False := by
      rintro (h | h)
      · exact (Nat.ne_of_gt lo) ((full_index sel ctx).distinct _ (hi.le.trans sel.extent_le) _ (Nat.zero_le _) h)
      · exact (Nat.ne_of_lt hi) ((full_index sel ctx).distinct _ (hi.le.trans sel.extent_le) _ sel.extent_le h)
    rcases mem_union.1 (cover ▸ mark) with inF | inJ
    · exact impossible ((F.frame.owners _ on _ inF S.nb₃.symm).imp And.right And.right)
    · exact impossible ((J.frame.owners _ on _ inJ S.nb₃.symm).imp And.right And.right)
  apply OpenWord.certificate_of_normalized
  intro f required
  obtain ⟨Y,e,sg,family,coords⟩ := ColourChange.two_starts (f F.left) (f J.left) F.sense
  have sg' : Y.sign J.sense=true := signs ▸ sg
  obtain ⟨body,ls,shape,finish,allowed,_,reads⟩ := complete_path_letters T ctx d clean hK oH dH same C ok order
    Y f required regular
  refine ⟨Y,?_⟩
  rcases coords with ⟨p₁,p₂⟩ | ⟨p₁,p₂⟩
  · exact two_run_placement T ctx C F J fm jn sep cover family Y f required sg sg' p₁ p₂ shape finish allowed reads
  · have swapped : C.openVariables=n.arms∪m.arms := cover.trans (union_comm ..)
    exact two_run_placement T ctx C J F jn fm sep.symm swapped family Y f required sg' sg p₁ p₂ shape finish allowed reads

theorem all_spanning_physical [OneOpen.Tables scalarRows] [TwoOpen.Tables scalarRows] {n : ℕ} (failure : CoreFailure n G) (S : Stmt.ObstructionTheorem) (ends : ShortAfterErase)
    (ok : (R).Admissible ps) (full : sel.Entire) (every : ∀ e ∈ C.openRuns, Spans sel e) {xs : List ℕ} {last : ℕ}
    (order : xs++[last]=nodes sel) : (C.word (zone sel) ctx.oriented xs last).FrontCertificate := by
  rcases spanning_cases T ctx d clean C failure S ends every with none | ⟨a,ha,only⟩ |
      ⟨m,hm,only⟩ | ⟨m,hm,n,hn,apart,only⟩
  · exact closed_physical T ctx d clean hK oH dH same C ok full none order
  · exact shared_physical T ctx d clean hK oH dH same C failure S ends ok full ha only order
  · exact spanning_physical T ctx d clean hK oH dH same C ok full hm (every m hm) only order
  · exact two_spanning_physical T ctx d clean hK oH dH same C ok full hm hn apart
      (every m hm) (every n hn) only order

theorem unbranched_physical [OneOpen.Tables scalarRows] [TwoOpen.Tables scalarRows] {n D : ℕ} (failure : CoreFailure n G) (S : Stmt.ObstructionTheorem) (ends : ShortAfterErase)
    (ok : (R).Admissible ps) (range : sel.range=.fullPath D) {xs : List ℕ} {last : ℕ}
    (order : xs++[last]=nodes sel) : (C.word (zone sel) ctx.oriented xs last).FrontCertificate := by
  have full : sel.Entire := by
    intro k l h
    rw [range] at h
    contradiction
  exact all_spanning_physical T ctx d clean hK oH dH same C failure S ends ok full
    (fun _ hm => full_spans T ctx d clean C range hm) order

end Seven.LegCut
