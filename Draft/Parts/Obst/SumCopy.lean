module

public import Draft.Parts.Obst.Contract

@[expose] public section

/-!
# Copies of three-sums

A graph on `Fin 8` is given by a list `U` of edges.  A *side* of A is a set X of vertices with a map
`g : Fin 8 → ℕ` such that the vertices of U other than `j` go injectively to X and every arc of A inside X is an
edge of U.  If both sides of a cut with three arcs are described in this way, and the cut arcs join the k-th
neighbours of the two deleted vertices, then a relabelling `ρ` of a table graph that is checked by `decide`
(`SumOK`) gives a copy of the table graph in A (`sum_copy`).

The sides come from the contractions: `side_of_copy` for a contraction which is a copy of U, `side_tri` for a
triangle, and `side_norm` moves a side along an automorphism of U (for the cube).
-/
namespace Seven.Obst
open Seven

/-- the vertices of a list of edges -/
def vsL (U : List (Fin 8 × Fin 8)) : List (Fin 8) := U.map Prod.fst ++ U.map Prod.snd

/-- the neighbours of j -/
def nbL (U : List (Fin 8 × Fin 8)) (j : Fin 8) : List (Fin 8) :=
  (U.filter fun e => e.1 == j).map Prod.snd ++ (U.filter fun e => e.2 == j).map Prod.fst

/-- the k-th neighbour of j -/
def qq (U : List (Fin 8 × Fin 8)) (j : Fin 8) (k : ℕ) : Fin 8 := (nbL U j).getD k 0

theorem mem_vsL {U : List (Fin 8 × Fin 8)} {a : Fin 8} : a ∈ vsL U ↔ ∃ b, (a, b) ∈ U ∨ (b, a) ∈ U := by
  unfold vsL
  simp only [List.mem_append, List.mem_map, Prod.exists]
  constructor
  · rintro (⟨x, y, h, rfl⟩ | ⟨x, y, h, rfl⟩)
    · exact ⟨y, Or.inl h⟩
    · exact ⟨x, Or.inr h⟩
  · rintro ⟨b, h | h⟩
    · exact Or.inl ⟨a, b, h, rfl⟩
    · exact Or.inr ⟨b, a, h, rfl⟩

theorem mem_nbL {U : List (Fin 8 × Fin 8)} {j v : Fin 8} : v ∈ nbL U j ↔ (j, v) ∈ U ∨ (v, j) ∈ U := by
  unfold nbL
  simp only [List.mem_append, List.mem_map, List.mem_filter, beq_iff_eq, Prod.exists]
  constructor
  · rintro (⟨x, y, ⟨h, rfl⟩, rfl⟩ | ⟨x, y, ⟨h, rfl⟩, rfl⟩)
    · exact Or.inl h
    · exact Or.inr h
  · rintro (h | h)
    · exact Or.inl ⟨j, v, ⟨h, rfl⟩, rfl⟩
    · exact Or.inr ⟨v, j, ⟨h, rfl⟩, rfl⟩

theorem qq_mem {U : List (Fin 8 × Fin 8)} {j : Fin 8} (h3 : (nbL U j).length = 3) {k : ℕ} (hk : k < 3) :
    qq U j k ∈ nbL U j := by
  unfold qq
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
  exact List.getElem_mem _

theorem qq_of_mem {U : List (Fin 8 × Fin 8)} {j v : Fin 8} (h3 : (nbL U j).length = 3) (hv : v ∈ nbL U j) :
    ∃ k < 3, v = qq U j k := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hv
  refine ⟨i, by omega, ?_⟩
  unfold qq
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  rfl

/-- a side of A -/
structure Side (A : Finset (ℕ × ℕ)) (X : Finset ℕ) (U : List (Fin 8 × Fin 8)) (j : Fin 8) (g : Fin 8 → ℕ) :
    Prop where
  inj : ∀ a b, a ∈ vsL U → b ∈ vsL U → a ≠ j → b ≠ j → g a = g b → a = b
  mem : ∀ a, a ∈ vsL U → a ≠ j → g a ∈ X
  ins : ∀ e ∈ A, e.1 ∈ X → e.2 ∈ X → ∃ u v, (u, v) ∈ U ∧ u ≠ j ∧ v ≠ j ∧ (e = (g u, g v) ∨ e = (g v, g u))

/-- the relabelling, read from a list -/
def rh (ρ : List (Fin 8 × Bool)) (i : ℕ) : Fin 8 × Bool := ρ.getD i (0, false)

/-- the map of the three-sum: `true` for the side X -/
def sumMap (g g' : Fin 8 → ℕ) (ρ : List (Fin 8 × Bool)) (i : ℕ) : ℕ := cond (rh ρ i).2 (g' (rh ρ i).1) (g (rh ρ i).1)

/-- the conditions on the relabelling, checked by `decide` -/
def SumOK (U : List (Fin 8 × Fin 8)) (j : Fin 8) (U' : List (Fin 8 × Fin 8)) (j' : Fin 8) (N : ℕ)
    (E : List (ℕ × ℕ)) (ρ : List (Fin 8 × Bool)) : Prop :=
  (∀ a < N, ∀ b < N, rh ρ a = rh ρ b → a = b) ∧
  (∀ a < N, (rh ρ a).1 ∈ vsL (cond (rh ρ a).2 U' U) ∧ (rh ρ a).1 ≠ cond (rh ρ a).2 j' j) ∧
  (∀ e ∈ U, e.1 ≠ j → e.2 ≠ j → ∃ f ∈ E, (rh ρ f.1 = (e.1, false) ∧ rh ρ f.2 = (e.2, false)) ∨
    (rh ρ f.1 = (e.2, false) ∧ rh ρ f.2 = (e.1, false))) ∧
  (∀ e ∈ U', e.1 ≠ j' → e.2 ≠ j' → ∃ f ∈ E, (rh ρ f.1 = (e.1, true) ∧ rh ρ f.2 = (e.2, true)) ∨
    (rh ρ f.1 = (e.2, true) ∧ rh ρ f.2 = (e.1, true))) ∧
  (∀ k < 3, ∃ f ∈ E, (rh ρ f.1 = (qq U' j' k, true) ∧ rh ρ f.2 = (qq U j k, false)) ∨
    (rh ρ f.1 = (qq U j k, false) ∧ rh ρ f.2 = (qq U' j' k, true)))

/-- the conclusion: a copy of the table graph -/
def CopyOf (A : Finset (ℕ × ℕ)) (N : ℕ) (E : List (ℕ × ℕ)) (G : ℕ → ℕ) : Prop :=
  (∀ a b, a < N → b < N → G a = G b → a = b) ∧ ∀ x ∈ A, ∃ e ∈ E, x = (G e.1, G e.2) ∨ x = (G e.2, G e.1)

theorem fin_edge {E : List (ℕ × ℕ)} {ρ : List (Fin 8 × Bool)} {g g' : Fin 8 → ℕ} {x : ℕ × ℕ}
    {p p' : Fin 8 × Bool} (hx : Pr x (cond p.2 (g' p.1) (g p.1)) (cond p'.2 (g' p'.1) (g p'.1)))
    (hf : ∃ f ∈ E, (rh ρ f.1 = p ∧ rh ρ f.2 = p') ∨ (rh ρ f.1 = p' ∧ rh ρ f.2 = p)) :
    ∃ e ∈ E, x = (sumMap g g' ρ e.1, sumMap g g' ρ e.2) ∨ x = (sumMap g g' ρ e.2, sumMap g g' ρ e.1) := by
  obtain ⟨f, hf, ⟨r1, r2⟩ | ⟨r1, r2⟩⟩ := hf <;> refine ⟨f, hf, ?_⟩ <;> unfold sumMap <;> rw [r1, r2]
  · exact hx
  · exact hx.symm

theorem sum_copy {A : Finset (ℕ × ℕ)} {X Y : Finset ℕ} {U U' : List (Fin 8 × Fin 8)} {j j' : Fin 8}
    {g g' : Fin 8 → ℕ} {N : ℕ} {E : List (ℕ × ℕ)} {ρ : List (Fin 8 × Bool)}
    (part : ∀ v ∈ supp A, v ∈ X ∨ v ∈ Y) (disj : ∀ v ∈ X, v ∉ Y)
    (SY : Side A Y U j g) (SX : Side A X U' j' g')
    (HC : ∀ e ∈ A, (e.1 ∈ X ∧ e.2 ∈ Y) ∨ (e.1 ∈ Y ∧ e.2 ∈ X) → ∃ k < 3, Pr e (g' (qq U' j' k)) (g (qq U j k)))
    (ok : SumOK U j U' j' N E ρ) : CopyOf A N E (sumMap g g' ρ) := by
  obtain ⟨oinj, oval, oY, oX, oC⟩ := ok
  refine ⟨fun a b ha hb e => oinj a ha b hb ?_, fun x hx => ?_⟩
  · have va := oval a ha
    have vb := oval b hb
    unfold sumMap at e
    revert e va vb
    generalize rh ρ a = pa
    generalize rh ρ b = pb
    obtain ⟨u, su⟩ := pa
    obtain ⟨v, sv⟩ := pb
    intro e va vb
    cases su <;> cases sv <;> simp only [Bool.cond_true, Bool.cond_false] at e va vb
    · rw [SY.inj u v va.1 vb.1 va.2 vb.2 e]
    · have m := SY.mem u va.1 va.2
      rw [e] at m
      exact absurd m (disj _ (SX.mem v vb.1 vb.2))
    · have m := SY.mem v vb.1 vb.2
      rw [← e] at m
      exact absurd m (disj _ (SX.mem u va.1 va.2))
    · rw [SX.inj u v va.1 vb.1 va.2 vb.2 e]
  · have h1 := part _ (fst_mem_supp hx)
    have h2 := part _ (snd_mem_supp hx)
    have pr : ∀ {a b : ℕ}, x = (a, b) ∨ x = (b, a) → Pr x a b := fun h => h
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · obtain ⟨u, v, huv, hu, hv, r⟩ := SX.ins x hx h1 h2
      exact fin_edge (p := (u, true)) (p' := (v, true)) (pr r) (oX (u, v) huv hu hv)
    · obtain ⟨k, hk, q⟩ := HC x hx (Or.inl ⟨h1, h2⟩)
      exact fin_edge (p := (qq U' j' k, true)) (p' := (qq U j k, false)) q (oC k hk)
    · obtain ⟨k, hk, q⟩ := HC x hx (Or.inr ⟨h1, h2⟩)
      exact fin_edge (p := (qq U' j' k, true)) (p' := (qq U j k, false)) q (oC k hk)
    · obtain ⟨u, v, huv, hu, hv, r⟩ := SY.ins x hx h1 h2
      exact fin_edge (p := (u, false)) (p' := (v, false)) (pr r) (oY (u, v) huv hu hv)

/-! ## The cut arcs -/

section Cut
variable {A : Finset (ℕ × ℕ)} {X : Finset ℕ}

theorem hc_of {U U' : List (Fin 8 × Fin 8)} {j j' : Fin 8} {g g' : Fin 8 → ℕ}
    (one : ∀ w, w ∉ X → (nbs A w ∩ X).card ≤ 1)
    (hout : ∀ w ∈ outers A X, ∃ k < 3, w = g (qq U j k))
    (ht : ∀ k < 3, g' (qq U' j' k) ∈ X ∧ Nb A (g (qq U j k)) (g' (qq U' j' k))) :
    ∀ e ∈ A, (e.1 ∈ X ∧ e.2 ∈ supp A \ X) ∨ (e.1 ∈ supp A \ X ∧ e.2 ∈ X) →
      ∃ k < 3, Pr e (g' (qq U' j' k)) (g (qq U j k)) := by
  have key : ∀ e ∈ A, ∀ x w, Pr e x w → x ∈ X → w ∉ X → ∃ k < 3, Pr e (g' (qq U' j' k)) (g (qq U j k)) := by
    intro e he x w q hx hw
    obtain ⟨k, hk, rfl⟩ := hout w (mem_outers.2 ⟨hw, x, hx, pr_nb (pr_symm q) he⟩)
    obtain ⟨tX, tn⟩ := ht k hk
    have : x = g' (qq U' j' k) := by
      apply Finset.card_le_one.1 (one _ hw)
      · exact Finset.mem_inter.2 ⟨mem_nbs.2 (pr_nb (pr_symm q) he), hx⟩
      · exact Finset.mem_inter.2 ⟨mem_nbs.2 tn, tX⟩
    exact ⟨k, hk, this ▸ q⟩
  rintro e he (⟨h1, h2⟩ | ⟨h1, h2⟩)
  · exact key e he e.1 e.2 (Or.inl rfl) h1 (Finset.mem_sdiff.1 h2).2
  · exact key e he e.2 e.1 (Or.inr rfl) h2 (Finset.mem_sdiff.1 h1).2

theorem cut_compl : (cut A (supp A \ X)).card = (cut A X).card := by
  congr 1
  ext e
  simp only [mem_cut, Finset.mem_sdiff]
  constructor
  · rintro ⟨he, h⟩
    refine ⟨he, fun k => h ?_⟩
    have := fst_mem_supp he
    have := snd_mem_supp he
    tauto
  · rintro ⟨he, h⟩
    refine ⟨he, fun k => h ?_⟩
    have := fst_mem_supp he
    have := snd_mem_supp he
    tauto

end Cut

/-! ## Sides from copies -/

section Sides
variable {A : Finset (ℕ × ℕ)} {X : Finset ℕ} {z : ℕ} {s : ℕ → Bool}

/-- the side Y = supp A \ X, when the contraction of X is a copy of U -/
theorem side_of_copy (hz : z ∉ supp A) (hn : (cut A X).Nonempty) {U : List (Fin 8 × Fin 8)} {g : Fin 8 → ℕ}
    {j : Fin 8} (h3 : (nbL U j).length = 3)
    (hm : ∀ x ∈ collapse A X z s, ∃ u v, (u, v) ∈ U ∧ (x = (g u, g v) ∨ x = (g v, g u)))
    (hr : ∀ u v, (u, v) ∈ U → (g u, g v) ∈ collapse A X z s ∨ (g v, g u) ∈ collapse A X z s)
    (hi : ∀ a b, a ∈ vsL U → b ∈ vsL U → g a = g b → a = b) (hj : j ∈ vsL U) (gj : g j = z) :
    Side A (supp A \ X) U j g ∧ (∀ w ∈ outers A X, ∃ k < 3, w = g (qq U j k)) ∧
      (∀ k < 3, g (qq U j k) ∈ outers A X) := by
  have suppB := supp_collapse (A := A) (X := X) (z := z) (s := s) hn
  have arc : ∀ a b, (a, b) ∈ U ∨ (b, a) ∈ U → Nb (collapse A X z s) (g a) (g b) := by
    intro a b h
    rcases h with h | h
    · rcases hr a b h with r | r
      · exact Nb.of_mem r
      · exact Nb.of_mem' r
    · rcases hr b a h with r | r
      · exact Nb.of_mem' r
      · exact Nb.of_mem r
  refine ⟨⟨fun a b ha hb _ _ e => hi a b ha hb e, fun a ha aj => ?_, fun e he h1 h2 => ?_⟩, ?_, ?_⟩
  · obtain ⟨b, hb⟩ := mem_vsL.1 ha
    have m := (arc a b hb).left_mem
    rw [suppB, Finset.mem_insert] at m
    rcases m with m | m
    · exact absurd (hi a j ha hj (m.trans gj.symm)) aj
    · exact m
  · have eB : e ∈ collapse A X z s :=
      Finset.mem_union_left _ (mem_del.2 ⟨he, (Finset.mem_sdiff.1 h1).2, (Finset.mem_sdiff.1 h2).2⟩)
    obtain ⟨u, v, huv, r⟩ := hm e eB
    have e1 := fst_mem_supp he
    have e2 := snd_mem_supp he
    have uj : u ≠ j := by
      rintro rfl
      rcases r with rfl | rfl
      · exact hz (gj ▸ e1)
      · exact hz (gj ▸ e2)
    have vj : v ≠ j := by
      rintro rfl
      rcases r with rfl | rfl
      · exact hz (gj ▸ e2)
      · exact hz (gj ▸ e1)
    exact ⟨u, v, huv, uj, vj, r⟩
  · intro w hw
    obtain ⟨u, v, huv, r⟩ := hm _ (newArc_mem (z := z) (s := s) hw)
    have uv : u ∈ vsL U ∧ v ∈ vsL U := ⟨mem_vsL.2 ⟨v, Or.inl huv⟩, mem_vsL.2 ⟨u, Or.inr huv⟩⟩
    have q : Pr (newArc z s w) (g u) (g v) := r
    rcases pr_pair (newArc_pr z s w) q with ⟨a1, a2⟩ | ⟨a1, a2⟩
    · obtain rfl := hi u j uv.1 hj (a1.symm.trans gj.symm)
      obtain ⟨k, hk, e⟩ := qq_of_mem h3 (mem_nbL.2 (Or.inl huv))
      exact ⟨k, hk, a2.trans (congrArg g e)⟩
    · obtain rfl := hi v j uv.2 hj (a1.symm.trans gj.symm)
      obtain ⟨k, hk, e⟩ := qq_of_mem h3 (mem_nbL.2 (Or.inr huv))
      exact ⟨k, hk, a2.trans (congrArg g e)⟩
  · intro k hk
    have n := arc j (qq U j k) (mem_nbL.1 (qq_mem h3 hk))
    obtain ⟨e, he, q⟩ := nb_pr n
    rw [gj] at q
    exact collapse_new he hz q

theorem mem_arcsOf {g : Fin 8 → ℕ} {l : List (Fin 8 × Fin 8)} {x : ℕ × ℕ} :
    x ∈ arcsOf g l ↔ ∃ e ∈ l, x = (g e.1, g e.2) := by
  simp only [arcsOf, List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨e, h, rfl⟩
    exact ⟨e, h, rfl⟩
  · rintro ⟨e, h, rfl⟩
    exact ⟨e, h, rfl⟩

theorem mem_arcsOf_swap {g : Fin 8 → ℕ} {l : List (Fin 8 × Fin 8)} {x : ℕ × ℕ} :
    x ∈ arcsOf g (l.map Prod.swap) ↔ ∃ e ∈ l, x = (g e.2, g e.1) := by
  rw [mem_arcsOf]
  constructor
  · rintro ⟨e, h, rfl⟩
    obtain ⟨e', h', rfl⟩ := List.mem_map.1 h
    exact ⟨e', h', rfl⟩
  · rintro ⟨e, h, rfl⟩
    exact ⟨e.swap, List.mem_map.2 ⟨e, h, rfl⟩, rfl⟩

/-- copies of the sporadic lists -/
theorem copy_facts {B : Finset (ℕ × ℕ)} {l : List (Fin 8 × Fin 8)} {g : Fin 8 → ℕ} {U : List (Fin 8 × Fin 8)}
    (hB : B = arcsOf g l ∨ B = arcsOf g (l.map Prod.swap)) (hg : Set.InjOn g ↑(supp l.toFinset))
    (hlU : ∀ e ∈ l, e ∈ U ∨ e.swap ∈ U) (hUl : ∀ e ∈ U, e ∈ l ∨ e.swap ∈ l) :
    (∀ x ∈ B, ∃ u v, (u, v) ∈ U ∧ (x = (g u, g v) ∨ x = (g v, g u))) ∧
    (∀ u v, (u, v) ∈ U → (g u, g v) ∈ B ∨ (g v, g u) ∈ B) ∧
    (∀ a b, a ∈ vsL U → b ∈ vsL U → g a = g b → a = b) := by
  have mB : ∀ x ∈ B, ∃ e ∈ l, x = (g e.1, g e.2) ∨ x = (g e.2, g e.1) := by
    intro x hx
    rcases hB with rfl | rfl
    · obtain ⟨e, h, r⟩ := mem_arcsOf.1 hx
      exact ⟨e, h, Or.inl r⟩
    · obtain ⟨e, h, r⟩ := mem_arcsOf_swap.1 hx
      exact ⟨e, h, Or.inr r⟩
  have inl : ∀ a, a ∈ vsL U → a ∈ supp l.toFinset := by
    intro a ha
    obtain ⟨b, hb⟩ := mem_vsL.1 ha
    rcases hb with hb | hb <;> rcases hUl _ hb with h | h
    · exact fst_mem_supp (e := (a, b)) (List.mem_toFinset.2 h)
    · exact snd_mem_supp (e := (b, a)) (List.mem_toFinset.2 h)
    · exact snd_mem_supp (e := (b, a)) (List.mem_toFinset.2 h)
    · exact fst_mem_supp (e := (a, b)) (List.mem_toFinset.2 h)
  refine ⟨fun x hx => ?_, fun u v huv => ?_, fun a b ha hb e => hg (inl a ha) (inl b hb) e⟩
  · obtain ⟨e, he, r⟩ := mB x hx
    rcases hlU e he with h | h
    · exact ⟨e.1, e.2, h, r⟩
    · exact ⟨e.2, e.1, h, r.symm⟩
  · rcases hB with rfl | rfl <;> rcases hUl _ huv with h | h
    · exact Or.inl (mem_arcsOf.2 ⟨_, h, rfl⟩)
    · exact Or.inr (mem_arcsOf.2 ⟨_, h, rfl⟩)
    · exact Or.inr (mem_arcsOf_swap.2 ⟨_, h, rfl⟩)
    · exact Or.inl (mem_arcsOf_swap.2 ⟨_, h, rfl⟩)

end Sides

end Seven.Obst
