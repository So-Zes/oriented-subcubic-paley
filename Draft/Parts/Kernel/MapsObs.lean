module

public import Draft.Parts.Obst.TablesNeeded
public import Draft.Parts.Kernel.Bridge
public import Draft.Parts.Kernel.ObsMap
public import Draft.Parts.Kernel.TernMask

@[expose] public section

/-!
# Tables of maps or members of the list

`MapsOrObs n E` (in `Parts.Obst.TablesNeeded`) is about every orientation of every copy of a graph, also with
missing edges.  The copies in an arc set `A` under `g` are described by one digit per edge (`tern`): 0 if
neither direction is in `A`, 1 for the direction of the list, 2 for the other one.  A table checks that all
`3 ^ |E|` digit vectors lie in the union `coverT` of the vectors respected by one of the labellings of the list
`L` (`labP`, `respT`) and of those containing one of the arc sets of the list `obs` (`obsP`, `inT`), each of
which is a member of the list of obstructions on the numbers; the sets of vectors are bits of numbers
(`Parts.Kernel.TernMask`).  `mapsOrObs_of` carries this to any arc set with `pullLabel` and
`Obstruction.ofInj`.
-/
namespace Seven.Tables
open Seven

/-- the arc `a → b` of the tournament, on numbers -/
def arcB (a b : ℕ) : Bool := Slice.arcN a b != 0

/-- the edge has the digit `d` and its ends the labels `a`, `b` -/
def fitT (d a b : ℕ) : Bool := d == 0 || (d == 1 && arcB a b) || (d == 2 && arcB b a)

/-- the labelling `f` respects the digit vector `c` -/
def respT (E : List (ℕ × ℕ)) (f c : List ℕ) : Bool :=
  (List.range E.length).all fun i => fitT (c.getD i 0) (f.getD (E.getD i (0, 0)).1 0) (f.getD (E.getD i (0, 0)).2 0)

/-- the arc `x` belongs to the orientation described by `c` -/
def inT (E : List (ℕ × ℕ)) (c : List ℕ) (x : ℕ × ℕ) : Bool :=
  (List.range E.length).any fun i =>
    (E.getD i (0, 0) == x && c.getD i 0 == 1) || (E.getD i (0, 0) == x.swap && c.getD i 0 == 2)

/-- the check of one digit vector -/
def okT (E : List (ℕ × ℕ)) (L : List (List ℕ)) (obs : List (List (ℕ × ℕ))) (c : List ℕ) : Bool :=
  L.any (fun f => respT E f c) || obs.any fun S => S.all (inT E c)

theorem arcB_paley {a b : Fin 7} (h : arcB a.val b.val = true) : paley a b := by
  have : Slice.arcN a.val b.val ≠ 0 := by simpa [arcB] using h
  exact (arc_iff_paley a b).1 (Slice.arcN_ne_zero.1 this)

theorem fitT_one {a b : ℕ} (h : fitT 1 a b = true) : arcB a b = true := by
  simpa [fitT] using h

theorem fitT_two {a b : ℕ} (h : fitT 2 a b = true) : arcB b a = true := by
  simpa [fitT] using h

section Transfer
variable {V : Type} [DecidableEq V]

/-- the digit of edge `i` in `A` under `g` -/
def tern (A : Finset (V × V)) (g : ℕ → V) (E : List (ℕ × ℕ)) (i : ℕ) : ℕ :=
  if (g (E.getD i (0, 0)).1, g (E.getD i (0, 0)).2) ∈ A then 1
  else if (g (E.getD i (0, 0)).2, g (E.getD i (0, 0)).1) ∈ A then 2 else 0

/-- the digit vector of `A` -/
def codeOf (A : Finset (V × V)) (g : ℕ → V) (E : List (ℕ × ℕ)) : List ℕ := (List.range E.length).map (tern A g E)

theorem tern_lt (A : Finset (V × V)) (g : ℕ → V) (E : List (ℕ × ℕ)) (i : ℕ) : tern A g E i < 3 := by
  unfold tern; split_ifs <;> omega

theorem tern_one {A : Finset (V × V)} {g : ℕ → V} {E : List (ℕ × ℕ)} {i : ℕ} (h : tern A g E i = 1) :
    (g (E.getD i (0, 0)).1, g (E.getD i (0, 0)).2) ∈ A := by
  unfold tern at h; split_ifs at h with h1 <;> simp_all

theorem tern_two {A : Finset (V × V)} {g : ℕ → V} {E : List (ℕ × ℕ)} {i : ℕ} (h : tern A g E i = 2) :
    (g (E.getD i (0, 0)).2, g (E.getD i (0, 0)).1) ∈ A := by
  unfold tern at h; split_ifs at h with h1 h2 <;> simp_all

theorem codeOf_length (A : Finset (V × V)) (g : ℕ → V) (E : List (ℕ × ℕ)) : (codeOf A g E).length = E.length := by
  simp [codeOf]

theorem codeOf_lt (A : Finset (V × V)) (g : ℕ → V) (E : List (ℕ × ℕ)) : ∀ x ∈ codeOf A g E, x < 3 := by
  intro x hx
  obtain ⟨i, _, rfl⟩ := List.mem_map.1 hx
  exact tern_lt A g E i

theorem codeOf_getD {A : Finset (V × V)} {g : ℕ → V} {E : List (ℕ × ℕ)} {i : ℕ} (hi : i < E.length) :
    (codeOf A g E).getD i 0 = tern A g E i := by
  simp [codeOf, List.getD_eq_getElem?_getD, hi]

theorem getD_edge {E : List (ℕ × ℕ)} {i : ℕ} (hi : i < E.length) : E.getD i (0, 0) = E[i] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]

theorem maps_of_respT {A : Finset (V × V)} {E : List (ℕ × ℕ)} {n : ℕ} {g : ℕ → V} (ori : Oriented A)
    (inj : InjBelow g n) (hE : ∀ e ∈ E, e.1 < n ∧ e.2 < n) (cov : Covers A g E) {f : List ℕ}
    (hf : ∀ x ∈ f, x < 7) (r : respT E f (codeOf A g E) = true) : Maps A := by
  have hb := Slice.getD_bound hf
  refine ⟨pullLabel g n (fun v => f.getD v 0) hb, fun x hx => ?_⟩
  obtain ⟨e, he, c⟩ := cov x hx
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 he
  have ri := List.all_eq_true.1 r i (List.mem_range.2 hi)
  simp only [codeOf_getD hi, getD_edge hi] at ri
  have p1 := pullLabel_eq inj hb (hE _ he).1
  have p2 := pullLabel_eq inj hb (hE _ he).2
  rcases c with rfl | rfl
  · have t : tern A g E i = 1 := by unfold tern; rw [getD_edge hi]; simp [hx]
    rw [t] at ri
    have a := fitT_one ri
    rw [← p1, ← p2] at a
    exact arcB_paley a
  · have t : tern A g E i = 2 := by unfold tern; rw [getD_edge hi]; simp [hx, ori _ _ hx]
    rw [t] at ri
    have a := fitT_two ri
    rw [← p1, ← p2] at a
    exact arcB_paley a

theorem sub_of_inT {A : Finset (V × V)} {E : List (ℕ × ℕ)} {g : ℕ → V} {S : List (ℕ × ℕ)}
    (r : S.all (inT E (codeOf A g E)) = true) : mapA g S.toFinset ⊆ A := by
  intro x hx
  simp only [mapA, Finset.mem_image, List.mem_toFinset] at hx
  obtain ⟨⟨a, b⟩, hab, rfl⟩ := hx
  have q := List.all_eq_true.1 r _ hab
  obtain ⟨i, hi, q⟩ := List.any_eq_true.1 q
  have hi' := List.mem_range.1 hi
  rw [codeOf_getD hi'] at q
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at q
  rcases q with ⟨e, t⟩ | ⟨e, t⟩
  · have := tern_one t
    rw [e] at this
    exact this
  · have := tern_two t
    rw [e] at this
    exact this

omit [DecidableEq V] in
theorem injOn_of_lt {g : ℕ → V} {n : ℕ} (inj : InjBelow g n) {S : List (ℕ × ℕ)}
    (hS : ∀ x ∈ S, x.1 < n ∧ x.2 < n) : Set.InjOn g ↑(supp S.toFinset) := by
  have h : ∀ v ∈ supp S.toFinset, v < n := by
    intro v hv
    simp only [supp, Finset.mem_union, Finset.mem_image, List.mem_toFinset] at hv
    rcases hv with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
    · exact (hS x hx).1
    · exact (hS x hx).2
  exact fun a ha b hb e => inj a b (h a ha) (h b hb) e

end Transfer

/-! ### All digit vectors at once -/

/-- the labelling `f` allows the digit `d` at the edge `i` -/
def labP (E : List (ℕ × ℕ)) (f : List ℕ) (i d : ℕ) : Bool :=
  fitT d (f.getD (E.getD i (0, 0)).1 0) (f.getD (E.getD i (0, 0)).2 0)

/-- the arc set `S` allows the digit `d` at the edge `i`: an arc of `S` on that edge fixes the digit -/
def obsP (E : List (ℕ × ℕ)) (S : List (ℕ × ℕ)) (i d : ℕ) : Bool :=
  S.all fun x => (E.getD i (0, 0) != x || d == 1) && (E.getD i (0, 0) != x.swap || d == 2)

/-- every arc of `S` lies on an edge of `E` -/
def onE (E : List (ℕ × ℕ)) (S : List (ℕ × ℕ)) : Bool :=
  S.all fun x => (List.range E.length).any fun i => E.getD i (0, 0) == x || E.getD i (0, 0) == x.swap

/-- the digit vectors respected by a labelling of `L` or containing an arc set of `obs` -/
def coverT (E : List (ℕ × ℕ)) (L : List (List ℕ)) (obs : List (List (ℕ × ℕ))) : ℕ :=
  orTree 16 (L.map (fun f => maskP (labP E f) 0 E.length) ++ obs.map fun S => maskP (obsP E S) 0 E.length)

/-- a labelling of `k` vertices written as a number in base 7, vertex 0 the last digit -/
def dec7 : ℕ → ℕ → List ℕ
  | 0, _ => []
  | k + 1, w => w % 7 :: dec7 k (w / 7)

theorem dec7_lt : ∀ (k w : ℕ), ∀ x ∈ dec7 k w, x < 7
  | 0, _, x, h => by simp [dec7] at h
  | k + 1, w, x, h => by
    rcases List.mem_cons.1 h with rfl | h
    · exact Nat.mod_lt _ (by norm_num)
    · exact dec7_lt k _ x h

theorem dec7_all (k : ℕ) (W : List ℕ) : ∀ f ∈ W.map (dec7 k), ∀ x ∈ f, x < 7 := by
  intro f hf
  obtain ⟨w, _, rfl⟩ := List.mem_map.1 hf
  exact dec7_lt k w

/-- all digit vectors of length `m` -/
def allM (m : ℕ) : ℕ := maskP (fun _ _ => true) 0 m

theorem okT_of_cover {E : List (ℕ × ℕ)} {L : List (List ℕ)} {obs : List (List (ℕ × ℕ))}
    (chk : (allM E.length &&& coverT E L obs) = allM E.length) (hon : obs.all (onE E) = true)
    {c : List ℕ} (hl : c.length = E.length) (hc : ∀ x ∈ c, x < 3) : okT E L obs c = true := by
  rw [← hl] at chk
  obtain ⟨x, hx, b⟩ := orTree_bit 16 (mem_cover hc chk)
  simp only [okT, Bool.or_eq_true, List.any_eq_true]
  rcases List.mem_append.1 hx with hx | hx
  · obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hx
    rw [← hl, maskP_bit _ _ _ hc] at b
    refine Or.inl ⟨f, hf, List.all_eq_true.2 fun j hj => ?_⟩
    have := b j (by rw [hl]; exact List.mem_range.1 hj)
    simpa [labP] using this
  · obtain ⟨S, hS, rfl⟩ := List.mem_map.1 hx
    rw [← hl, maskP_bit _ _ _ hc] at b
    refine Or.inr ⟨S, hS, List.all_eq_true.2 fun x hxS => ?_⟩
    have ho := List.all_eq_true.1 (List.all_eq_true.1 hon S hS) x hxS
    obtain ⟨i, hi, e⟩ := List.any_eq_true.1 ho
    have hi' := List.mem_range.1 hi
    have bi := List.all_eq_true.1 (b i (by rw [hl]; exact hi')) x hxS
    simp only [Nat.zero_add, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at bi e
    simp only [inT, List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
    refine ⟨i, hi, ?_⟩
    rcases e with e | e
    · exact Or.inl ⟨e, bi.1.resolve_left (not_not.2 e)⟩
    · exact Or.inr ⟨e, bi.2.resolve_left (not_not.2 e)⟩

/-- a table of labellings and members of the list proves `MapsOrObs` -/
theorem mapsOrObs_of {n : ℕ} {E : List (ℕ × ℕ)} (hE : ∀ e ∈ E, e.1 < n ∧ e.2 < n) (L : List (List ℕ))
    (hL : ∀ f ∈ L, ∀ x ∈ f, x < 7) (obs : List (List (ℕ × ℕ))) (hobs : ∀ S ∈ obs, Obstruction S.toFinset)
    (hS : ∀ S ∈ obs, ∀ x ∈ S, x.1 < n ∧ x.2 < n) (hon : obs.all (onE E) = true)
    (chk : (allM E.length &&& coverT E L obs) = allM E.length) :
    MapsOrObs n E := by
  intro V _ A g ori inj cov
  have hc := okT_of_cover chk hon (codeOf_length A g E) (codeOf_lt A g E)
  simp only [okT, Bool.or_eq_true, List.any_eq_true] at hc
  rcases hc with ⟨f, hf, r⟩ | ⟨S, hS', r⟩
  · exact Or.inl (maps_of_respT ori inj hE cov (hL f hf) r)
  · exact Or.inr ⟨mapA g S.toFinset, sub_of_inT r, (hobs S hS').ofInj (injOn_of_lt inj (hS S hS'))⟩

/-! ### Renamed copies of a few members of the list -/

/-- the arcs of `C` with the vertex `v` renamed to `p[v]` -/
def renT (p : List ℕ) (C : List (ℕ × ℕ)) : List (ℕ × ℕ) := C.map fun e => (p.getD e.1 0, p.getD e.2 0)

/-- the arc sets named by the pairs `(k, p)`: `Cs[k]` renamed by `p` -/
def canT (Cs : List (List (ℕ × ℕ))) (P : List (ℕ × List ℕ)) : List (List (ℕ × ℕ)) :=
  P.map fun q => renT q.2 (Cs.getD q.1 [])

/-- `k` is an index of `Cs`, and `p` has no repeats and renames every vertex of `Cs[k]` -/
def goodT (Cs : List (List (ℕ × ℕ))) (q : ℕ × List ℕ) : Bool :=
  decide (q.1 < Cs.length) && decide q.2.Nodup &&
    (Cs.getD q.1 []).all fun e => decide (e.1 < q.2.length) && decide (e.2 < q.2.length)

theorem getD_inj {p : List ℕ} (nd : p.Nodup) {a b : ℕ} (ha : a < p.length) (hb : b < p.length)
    (e : p.getD a 0 = p.getD b 0) : a = b := by
  rw [List.getD_eq_getElem _ _ ha, List.getD_eq_getElem _ _ hb] at e
  exact nd.getElem_inj_iff.1 e

theorem obs_canT {Cs : List (List (ℕ × ℕ))} (hC : ∀ C ∈ Cs, Obstruction C.toFinset) {P : List (ℕ × List ℕ)}
    (hP : P.all (goodT Cs) = true) : ∀ S ∈ canT Cs P, Obstruction S.toFinset := by
  intro S hS
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hS
  have g := List.all_eq_true.1 hP q hq
  simp only [goodT, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at g
  obtain ⟨⟨hk, nd⟩, hv⟩ := g
  have mem : Cs.getD q.1 [] ∈ Cs := by
    rw [List.getD_eq_getElem _ _ hk]
    exact List.getElem_mem hk
  have e : (renT q.2 (Cs.getD q.1 [])).toFinset = mapA (fun v => q.2.getD v 0) (Cs.getD q.1 []).toFinset := by
    ext x
    simp [renT, mapA]
  rw [e]
  exact (hC _ mem).ofInj (injOn_of_lt (n := q.2.length) (fun a b ha hb h => getD_inj nd ha hb h) hv)

end Seven.Tables
