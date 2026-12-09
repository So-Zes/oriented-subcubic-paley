module

public import Draft.Core.OpenFront
public import Draft.Core.RouteBonds

@[expose] public section

/-!
# Extracting a word from any physical path with open arms

Read every crossing of the path as a fixed contact unless its arm was
eliminated by a mark. The remaining edges touching an open arm but no
path site become links. This treats shared arms and both ends of a run
in the same way and retains the sign of each original incidence.
-/

namespace Seven.PathWord

open Finset

/-- The path bonds carry their original signs. -/
def signedPath (G : ArcPin.ArcSet) (last : ℕ) : List ℕ → List (ℕ × Bool)
  | [] => []
  | v :: xs => (v,dir G v (xs.head?.getD last)) :: signedPath G last xs

@[simp] theorem signed_names (G : ArcPin.ArcSet) (v : ℕ) (xs : List ℕ) :
    (signedPath G v xs).map Prod.fst = xs := by
  induction xs with
  | nil => rfl
  | cons z xs ih => simp only [signedPath,List.map_cons,ih]

private theorem next_signed (G : ArcPin.ArcSet) (v : ℕ) (xs : List ℕ) :
    nextName v (signedPath G v xs) = xs.head?.getD v := by cases xs <;> rfl

@[simp] theorem signed_bonds (G : ArcPin.ArcSet) (v : ℕ) (xs : List ℕ) :
    bonds v (signedPath G v xs) = pathBonds G (xs ++ [v]) := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    rw [signedPath,bonds,next_signed,ih]
    cases xs <;> rfl

namespace MarkedArms

variable {G H : ArcPin.ArcSet} {I A : Finset ℕ} (M : MarkedArms G H I A)

def fixedContacts (G : ArcPin.ArcSet) (I A : Finset ℕ) : Finset (ℕ × WordContact) :=
  (((del G A).filter fun e => e.1 ∈ I ∧ e.2 ∉ I).image fun e => (e.1,.fixed e.2 false)) ∪
    (((del G A).filter fun e => e.1 ∉ I ∧ e.2 ∈ I).image fun e => (e.2,.fixed e.1 true))

def physicalContacts : Finset (ℕ × WordContact) :=
  (A.image fun a => (M.owner a,.marked (M.family.left a) (M.family.right a) (dir G a (M.owner a)))) ∪
    fixedContacts G I A

/-- All non-path arcs of the skeleton touching a variable open arm. -/
def openLinks (G : ArcPin.ArcSet) (I A O : Finset ℕ) : ArcPin.ArcSet :=
  (del (del G A) I).filter fun e => e.1 ∈ O ∨ e.2 ∈ O

/-- The extra conditions in R are read from the reduced graph's actual
remaining arcs (including the shore arcs of the unconverted runs). -/
def physicalWord (path : List (ℕ × Bool)) (last : ℕ) (O : Finset ℕ) (R : ArcPin.ArcSet) : OpenWord :=
  ⟨path,last,O,openLinks G I A O,R,M.physicalContacts⟩

private theorem fixed_ends {v b : ℕ} {s : Bool} (hc : (v,WordContact.fixed b s) ∈ M.physicalContacts) :
    v ∈ I ∧ b ∉ I := by
  rcases mem_union.1 hc with mark | fixed
  · obtain ⟨a,_,eq⟩ := mem_image.1 mark
    exact nomatch (Prod.mk.inj eq).2
  · rcases mem_union.1 fixed with pos | neg
    · obtain ⟨⟨x,y⟩,cut,eq⟩ := mem_image.1 pos
      cases eq
      exact (mem_filter.1 cut).2
    · obtain ⟨⟨x,y⟩,cut,eq⟩ := mem_image.1 neg
      cases eq
      exact ⟨(mem_filter.1 cut).2.2,(mem_filter.1 cut).2.1⟩

private theorem all_contacts {p : ℕ × WordContact} (hp : p ∈ M.physicalContacts) : p.1 ∈ I := by
  rcases p with ⟨v,t⟩
  cases t with
  | marked q r s =>
    rcases mem_union.1 hp with mark | fixed
    · obtain ⟨a,ha,eq⟩ := mem_image.1 mark
      exact (Prod.mk.inj eq).1 ▸ M.owner_mem a ha
    · rcases mem_union.1 fixed with pos | neg
      · obtain ⟨_,_,eq⟩ := mem_image.1 pos
        exact nomatch (Prod.mk.inj eq).2
      · obtain ⟨_,_,eq⟩ := mem_image.1 neg
        exact nomatch (Prod.mk.inj eq).2
  | fixed b s => exact (M.fixed_ends hp).1

private def castMarks {J : Finset ℕ} (same : J = I) : MarkedArms G H J A := same.symm ▸ M

private theorem cast_fields {J : Finset ℕ} (same : J = I) :
    (M.castMarks same).owner = M.owner ∧ (M.castMarks same).family.left = M.family.left ∧
      (M.castMarks same).family.right = M.family.right := by cases same; exact ⟨rfl,rfl,rfl⟩

/-- All geometric fields of an open word, read from an actual induced
path. The remaining data are the ordinary marks, the unlabelled arms O,
and the subgraph of boundary conditions R. -/
def physicalPatch {K : Finset ℕ} {xs : List ℕ} {v : ℕ}
    (route : TreeRoute G K (xs ++ [v])) (sites : (xs ++ [v]).toFinset = I) (o : Oriented G)
    {O : Finset ℕ} {R : ArcPin.ArcSet} (required : R ⊆ H) (spare : Disjoint (supp H) O)
    (outer : del G ((I ∪ A) ∪ O) ⊆ H) : OpenPatch G H A (M.physicalWord (signedPath G v xs) v O R) := by
  let W := M.physicalWord (signedPath G v xs) v O R
  have body : W.vertices = I := by simpa [W,physicalWord,OpenWord.vertices] using sites
  refine { marked := M.castMarks body, unchanged := spare, links_out := ?_, required := required,
           mark_at := ?_, fixed_at := ?_, cover := ?_ }
  · apply disjoint_left.2
    intro i hi hs
    exact (mem_sdiff.1 (supp_del (supp_mono (filter_subset _ _) hi))).2 (body ▸ hs)
  · intro a ha
    obtain ⟨owners,left,right⟩ := M.cast_fields body
    rw [owners,left,right]
    exact mem_union_left _ (mem_image_of_mem _ ha)
  · intro w b s hc
    rw [body]
    exact M.fixed_ends hc
  · rintro ⟨a,b⟩ he
    obtain ⟨edge,armA,armB⟩ := mem_del.1 he
    by_cases siteA : a ∈ I
    · by_cases siteB : b ∈ I
      · have toPath {w} (hw : w ∈ I) : w ∈ xs ++ [v] := List.mem_toFinset.1 (sites.symm ▸ hw)
        exact Or.inr (Or.inr (Or.inl ((signed_bonds G v xs).symm ▸ inside_bond route o (toPath siteA) (toPath siteB) edge)))
      · exact Or.inr (Or.inr (Or.inr ⟨a,b,false,mem_union_right _ (mem_union_left _
          (mem_image_of_mem _ (mem_filter.2 ⟨he,siteA,siteB⟩))),rfl⟩))
    · by_cases siteB : b ∈ I
      · exact Or.inr (Or.inr (Or.inr ⟨b,a,true,mem_union_right _ (mem_union_right _
          (mem_image_of_mem _ (mem_filter.2 ⟨he,siteA,siteB⟩))),rfl⟩))
      · by_cases openEnd : a ∈ O ∨ b ∈ O
        · exact Or.inr (Or.inl (mem_filter.2 ⟨mem_del.2 ⟨he,siteA,siteB⟩,openEnd⟩))
        · obtain ⟨oa,ob⟩ := not_or.1 openEnd
          exact Or.inl (outer (mem_del.2 ⟨edge,by simp [siteA,armA,oa],by simp [siteB,armB,ob]⟩))

/-- A nonempty terminal front suffices on the actual graph. -/
theorem physical_extension {K : Finset ℕ} {xs : List ℕ} {v : ℕ}
    (route : TreeRoute G K (xs ++ [v])) (sites : (xs ++ [v]).toFinset = I) (o : Oriented G)
    {O : Finset ℕ} {R : ArcPin.ArcSet} (required : R ⊆ H) (spare : Disjoint (supp H) O)
    (outer : del G ((I ∪ A) ∪ O) ⊆ H) (tested : (M.physicalWord (signedPath G v xs) v O R).FrontCertificate)
    {f : ℕ → Colour} (hf : QMap H f) : ∃ g, QMap G g ∧ ∀ w ∈ supp H, g w = f w := by
  let W := M.physicalWord (signedPath G v xs) v O R
  have nd : (W.path.map Prod.fst ++ [W.last]).Nodup := by simpa [W,physicalWord] using route.distinct
  have inside : ∀ p ∈ W.contacts, p.1 ∈ W.vertices := by
    intro p hp
    simpa [W,physicalWord,OpenWord.vertices,sites] using M.all_contacts hp
  exact (M.physicalPatch route sites o required spare outer).extend o (W.certificate_of_front nd inside tested) hf

end MarkedArms
end Seven.PathWord
