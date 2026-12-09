module

public import Draft.Core.RunColour
public import Draft.Core.RunObstruction

@[expose] public section

/-!
# The pin and its two length-three detours

A pin plan records the predecessor assigned to the third neighbour's
colour, the optional preceding blocking order, and the final blocking
order. Every such plan forces the same six-vertex beta configuration.
-/

namespace Seven.RunTable

open RunColour

/-- The five names distinguish the pinned vertex, the final pure vertex,
its third neighbour, and the two other neighbours of the pinned vertex. -/
structure PinPlan where
  pin : ℕ
  final : ℕ
  template : ℕ
  waiting : ℕ
  other : ℕ
  before : List ℕ
  after : List ℕ

def PinPlan.deleted (P : PinPlan) (a b : ℕ) : Finset ℕ := insert P.pin (remaining P.final a b P.before P.after)

def directed (s : Bool) (x y : ℕ) : ℕ × ℕ := if s then (x,y) else (y,x)

def PinPlan.request (P : PinPlan) (G : Finset (ℕ × ℕ)) := directed (dir G P.pin P.other) P.template P.other

/-- Local conditions used by both choices of the pin in 10.3. -/
structure PinPlan.Valid (P : PinPlan) (G : Finset (ℕ × ℕ)) (a b v q r : ℕ) : Prop where
  pure : Pure G P.final
  star : Star G P.pin P.final P.waiting P.other
  target : Nb G P.final P.template
  waitingIn : P.waiting ∈ remaining P.final a b P.before P.after
  rightLater : v ∈ {P.final} ∪ P.after.toFinset
  beforeOrder : BlockingOrder G (insert a (insert b ({P.final} ∪ P.after.toFinset))) P.before
  afterOrder : BlockingOrder G {P.final} P.after
  pinFree : P.pin ∉ remaining P.final a b P.before P.after
  finalFree : P.final ≠ a ∧ P.final ≠ b
  remote : ∀ z ∈ [q,r,P.template,P.other], z ∉ P.deleted a b

variable {G : Finset (ℕ × ℕ)} {P : PinPlan} {u a b v q r : ℕ}

/-- Any map realizing the two requests colours the entire graph. -/
theorem PinPlan.Valid.restore (valid : P.Valid G a b v q r) (o : Oriented G) (cubic : ∀ z ∈ supp G, deg G z = 3)
    (sa : Star G a u b q) (sb : Star G b v a r) (ua : (u,a) ∈ G) (qa : (q,a) ∈ G)
    (ab : (a,b) ∈ G) (br : (b,r) ∈ G) (mapped : Maps (insert (r,q) (insert (P.request G) (del G (P.deleted a b))))) :
    Maps G := by
  obtain ⟨f, hf⟩ := mapped
  have arc := hf (P.request G) (Finset.mem_insert_of_mem (Finset.mem_insert_self ..))
  have compatibility : incident (dir G P.pin P.other) (f P.template) (f P.other) := by
    cases eq : dir G P.pin P.other with
    | false => exact incident_false.2 (by simpa [PinPlan.request, directed, eq] using arc)
    | true => exact incident_true.2 (by simpa [PinPlan.request, directed, eq] using arc)
  refine maps_of_orders o cubic valid.pure valid.star.nb₁.symm valid.target sa sb ua qa ab br
    valid.rightLater valid.beforeOrder valid.afterOrder valid.pinFree ?_
    (hf.mono (fun _ hm => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))) (hf _ (Finset.mem_insert_self ..)) ?_
  · intro z hz
    have hm : z ∈ [q,r,P.template,P.other] := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz ⊢
      tauto
    simpa only [PinPlan.deleted, Finset.mem_insert, not_or] using valid.remote z hm
  · intro w s out signed
    rcases (valid.star.nb w).1 signed.nb with rfl | rfl | rfl
    · exact False.elim (out (by simp [remaining]))
    · exact False.elim (out valid.waitingIn)
    · rw [signed.eq_dir o]
      exact compatibility

private theorem detours_named {G : Finset (ℕ × ℕ)} {X : Finset ℕ} {e f : ℕ × ℕ} {i j k l : ℕ}
    (paths : [i,j,k,l].Nodup) (im : i ∈ X) (jm : j ∈ X) (km : k ∈ X) (lm : l ∈ X)
    (ext : e.1 ∉ X ∧ e.2 ∉ X ∧ f.1 ∉ X ∧ f.2 ∉ X)
    (first : ThreePath G e i j) (second : ThreePath G f k l) : ∃ h, Detours G X e f h := by
  let names : Fin 4 → ℕ := ![i,j,k,l]
  refine ⟨names, ?_, ?_, ext, first, second⟩
  · intro x y eq
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at paths
    fin_cases x <;> fin_cases y <;> simp_all [names]
  · intro x
    fin_cases x <;> assumption

/-- The middle two vertices of the substituted pin path may be in either
order, according to the sense of the exterior incidence at the pin. -/
theorem PinPlan.Valid.detours (valid : P.Valid G a b v q r) (o : Oriented G)
    (qa : (q,a) ∈ G) (ab : (a,b) ∈ G) (br : (b,r) ∈ G) :
    ∃ h, Detours G (P.deleted a b) (r,q) (P.request G) h := by
  let X := P.deleted a b
  have nodes : a ∈ X ∧ b ∈ X ∧ P.pin ∈ X ∧ P.final ∈ X := by simp [X, PinPlan.deleted, remaining]
  have free := valid.pinFree
  simp only [remaining, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, List.mem_toFinset,
    not_or] at free
  have notSame := o.ne_of_nb (Nb.of_mem ab)
  obtain ⟨pa, pb⟩ := valid.finalFree
  have ext : q ∉ X ∧ r ∉ X ∧ P.template ∉ X ∧ P.other ∉ X :=
    ⟨valid.remote _ (by simp), valid.remote _ (by simp), valid.remote _ (by simp), valid.remote _ (by simp)⟩
  have first : ThreePath G (r,q) b a := ⟨Nb.of_mem' br, Nb.of_mem' ab, Nb.of_mem' qa⟩
  unfold PinPlan.request directed
  split
  · apply detours_named _ nodes.2.1 nodes.1 nodes.2.2.2 nodes.2.2.1
      ⟨ext.2.1, ext.1, ext.2.2.1, ext.2.2.2⟩ first
      ⟨valid.target.symm, valid.star.nb₁.symm, valid.star.nb₃⟩
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or]
    grind
  · apply detours_named _ nodes.2.1 nodes.1 nodes.2.2.1 nodes.2.2.2
      ⟨ext.2.1, ext.1, ext.2.2.2, ext.2.2.1⟩ first
      ⟨valid.star.nb₃.symm, valid.star.nb₁, valid.target⟩
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or]
    grind

/-- Every valid pin plan in a core failure realizes the exceptional beta square. -/
theorem PinPlan.Valid.beta {n : ℕ} (valid : P.Valid G a b v q r) (failure : CoreFailure n G)
    (theoremS : Stmt.ObstructionTheorem) (ends : ShortAfterErase) (girth : Girth5 G) (sep : NoSharedPentagon G)
    (sa : Star G a u b q) (sb : Star G b v a r) (ua : (u,a) ∈ G) (qa : (q,a) ∈ G)
    (ab : (a,b) ∈ G) (br : (b,r) ∈ G) (nr : (q,r) ≠ P.request G) :
    BetaSquare (del G (P.deleted a b)) (r,q) (P.request G) := by
  obtain ⟨h, route⟩ := valid.detours failure.graph.oriented qa ab br
  apply (route.map_or_beta failure theoremS ends girth sep nr).resolve_left
  exact fun mapped => failure.bad (valid.restore failure.graph.oriented failure.graph.cubic sa sb ua qa ab br mapped)

end Seven.RunTable
