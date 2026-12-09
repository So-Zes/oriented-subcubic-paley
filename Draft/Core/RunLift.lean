module

public import Draft.Core.RunTable
public import Draft.Core.RunSurgery
public import Draft.Core.PairTransfer

@[expose] public section

/-!
# Transporting the two substituted paths to the original graph

Only vertex names that occur in a template have to be distinct. The four
interior names of the detours are separate and avoid every active old name.
-/

namespace Seven

variable {V W : Type*} [DecidableEq V] [DecidableEq W]

omit [DecidableEq W] in
/-- Neighbour preservation and injectivity on active vertices suffice to
pull the absence of overlapping pentagons back to a model. -/
theorem NoSharedPentagon.pull {B : Finset (V × V)} {G : Finset (W × W)} (sep : NoSharedPentagon G)
    (k : V → W) (inj : Set.InjOn k ↑(supp B))
    (nb : ∀ ⦃i j⦄, Nb B i j → Nb G (k i) (k j)) : NoSharedPentagon B := by
  have send {x a b c y : V} (p : PentPath B x a b c y) : PentPath G (k x) (k a) (k b) (k c) (k y) := by
    obtain ⟨nd, xa, ab, bc, cy⟩ := p
    have inside : ∀ i ∈ [x,a,b,c,y], i ∈ supp B := by
      intro i hi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl
      · exact xa.left_mem
      · exact xa.right_mem
      · exact ab.right_mem
      · exact bc.right_mem
      · exact cy.right_mem
    have image := nd.map_on (f := k) (fun i hi j hj => inj (inside i hi) (inside j hj))
    exact ⟨by simpa only [List.map_cons, List.map_nil] using image, nb xa, nb ab, nb bc, nb cy⟩
  intro x y a b c d e f xy p q
  obtain ⟨ad, be, cf⟩ := sep _ _ _ _ _ _ _ _ (nb xy) (send p) (send q)
  exact ⟨inj p.2.1.right_mem q.2.1.right_mem ad, inj p.2.2.1.right_mem q.2.2.1.right_mem be,
    inj p.2.2.2.1.right_mem q.2.2.2.1.right_mem cf⟩

namespace RunTable

open PairTable

omit [DecidableEq V] in
/-- Inject the active slots of the expanded graph into the two actual paths. -/
theorem no_shared_expand {G : Finset (V × V)} (sep : NoSharedPentagon G) {old l : List Edge}
    {e f : Edge} (sub : ∀ p ∈ old, p ∈ l) (he : e ∈ l) (hf : f ∈ l)
    {g : Fin 8 → V} (inj : Set.InjOn g ↑(supp l.toFinset)) (sent : Sends g old.toFinset G)
    {h : Fin 4 → V} (hinj : Function.Injective h) (apart : ∀ i ∈ supp l.toFinset, ∀ j, g i ≠ h j)
    (first : ThreePath G (g e.1,g e.2) (h 0) (h 1))
    (second : ThreePath G (g f.1,g f.2) (h 2) (h 3)) : NoSharedPentagon (expand old e f).toFinset := by
  let k : Slot → V := Sum.elim g h
  let active : Slot → Prop := Sum.elim (fun i => i ∈ supp l.toFinset) (fun _ => True)
  have arc {p : LiftEdge} (hp : p ∈ expand old e f) :
      active p.1 ∧ active p.2 ∧ Nb G (k p.1) (k p.2) := by
    rcases List.mem_append.1 hp with prev | step
    · obtain ⟨⟨i,j⟩, hm, rfl⟩ := List.mem_map.1 prev
      have orig := List.mem_toFinset.2 (sub _ hm)
      exact ⟨fst_mem_supp orig, snd_mem_supp orig, Or.inl (sent _ (List.mem_toFinset.2 hm))⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at step
      rcases step with rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨fst_mem_supp (List.mem_toFinset.2 he), trivial, first.start⟩
      · exact ⟨trivial, trivial, first.middle⟩
      · exact ⟨trivial, snd_mem_supp (List.mem_toFinset.2 he), first.finish⟩
      · exact ⟨fst_mem_supp (List.mem_toFinset.2 hf), trivial, second.start⟩
      · exact ⟨trivial, trivial, second.middle⟩
      · exact ⟨trivial, snd_mem_supp (List.mem_toFinset.2 hf), second.finish⟩
  have edge {i j : Slot} (m : Nb (expand old e f).toFinset i j) :
      active i ∧ active j ∧ Nb G (k i) (k j) := by
    rcases m with m | m
    · exact arc (List.mem_toFinset.1 m)
    · obtain ⟨hj, hi, ji⟩ := arc (List.mem_toFinset.1 m)
      exact ⟨hi, hj, ji.symm⟩
  have used {i} (hm : i ∈ supp (expand old e f).toFinset) : active i := by
    obtain ⟨_, m⟩ := mem_supp.1 hm
    exact (edge m).1
  apply sep.pull k _ (fun {_ _} m => (edge m).2.2)
  intro i hi j hj eq
  have ai := used hi
  have aj := used hj
  cases i with
  | inl i => cases j with
    | inl j => exact congrArg Sum.inl (inj ai aj eq)
    | inr j => exact False.elim (apart i ai j eq)
  | inr i => cases j with
    | inl j => exact False.elim (apart j aj i eq.symm)
    | inr j => exact congrArg Sum.inr (hinj eq)

omit [DecidableEq V] [DecidableEq W] in
theorem Through.send {A : Finset (V × V)} {B : Finset (W × W)} {g : V → W} (sent : Sends g A B)
    {x z y : V} (p : Through A x z y) : Through B (g x) (g z) (g y) :=
  p.imp (fun h => ⟨sent _ h.1, sent _ h.2⟩) (fun h => ⟨sent _ h.1, sent _ h.2⟩)

omit [DecidableEq V] in
theorem Through.left {A : Finset (V × V)} {x z y : V} (p : Through A x z y) : Nb A x z :=
  p.elim (fun h => Or.inl h.1) (fun h => Or.inr h.2)

omit [DecidableEq W] in
/-- The two closing vertices of the beta square remain distinct in the actual graph. -/
theorem BetaSquare.send {A : Finset (V × V)} {B : Finset (W × W)} {g : V → W} (sent : Sends g A B)
    (inj : Set.InjOn g ↑(supp A)) {e f : V × V} (beta : BetaSquare A e f) :
    BetaSquare B (g e.1,g e.2) (g f.1,g f.2) := by
  obtain ⟨z, w, nd, ey, fx, p, q⟩ := beta
  have used : ∀ i ∈ [e.1,e.2,f.1,f.2,z,w], i ∈ supp A := by
    intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl
    · exact fst_mem_supp (e := (e.1,f.2)) ey
    · exact snd_mem_supp (e := (f.1,e.2)) fx
    · exact fst_mem_supp (e := (f.1,e.2)) fx
    · exact snd_mem_supp (e := (e.1,f.2)) ey
    · exact p.left.right_mem
    · exact q.left.right_mem
  have image := nd.map_on (f := g) (fun i hi j hj => inj (used i hi) (used j hj))
  exact ⟨g z, g w, by simpa only [List.map_cons, List.map_nil] using image, sent _ ey, sent _ fx,
    p.send sent, q.send sent⟩

end RunTable
end Seven
