module

public import Draft.Core.OneArcModels

@[expose] public section

/-!
# A common numbering of the punctured beta model

The ends of the requested arc are 0 and 1, and the vertices opposite them
in the alternating square are 2 and 3. Its two remaining length-two paths
go through 4 and 5. Only their directions vary.
-/

namespace Seven.BetaChart

open PairTable

def path (s : Bool) (a m b : Fin 6) : List (Fin 6 × Fin 6) :=
  if s then [(b,m),(m,a)] else [(a,m),(m,b)]

def core (r t : Bool) : List (Fin 6 × Fin 6) :=
  [(0,3),(2,1),(2,3)] ++ path r 0 4 2 ++ path t 1 5 3

private def partner (a : Fin 8) : Fin 8 := Fin.ofNat 8 (a.val ^^^ 1)

private def order (s : Bool) (e : Edge) : Fin 6 → Fin 8 :=
  ![e.1,e.2,partner e.1,partner e.2,if s then 5 else 4,if s then 4 else 5]

private theorem models : ∀ s r t, ∀ e ∈ rim s,
    let A := (four s r true t true).toFinset
    let k := order s e
    (∀ i j, k i = k j → i = j) ∧ (∀ i, k i ∈ supp A) ∧
      (∀ v ∈ supp A, ∃ i, k i = v) ∧ ∃ (p q : Bool), ren k (core p q).toFinset = A.erase e := by
  decide +kernel

theorem ren_erase {V U : Type*} [DecidableEq V] [DecidableEq U] {g : V → U} {A : Finset (V × V)}
    (hg : Set.InjOn g (supp A)) {e : V × V} (he : e ∈ A) :
    ren g (A.erase e) = (ren g A).erase (g e.1,g e.2) := by
  ext d
  constructor
  · intro h
    obtain ⟨t,ht,rfl⟩ := mem_ren.1 h
    obtain ⟨ne,mem⟩ := Finset.mem_erase.1 ht
    exact Finset.mem_erase.2 ⟨fun eq => ne (injOn_arcs hg mem he eq),map_mem_ren mem⟩
  · intro h
    obtain ⟨ne,hA⟩ := Finset.mem_erase.1 h
    obtain ⟨t,ht,rfl⟩ := mem_ren.1 hA
    exact map_mem_ren (Finset.mem_erase.2 ⟨fun eq => ne (eq ▸ rfl),ht⟩)

structure View (G : Finset (ℕ × ℕ)) (X : Finset ℕ) (a b : ℕ) where
  names : Fin 6 ↪ ℕ
  p : Bool
  q : Bool
  left : names 0 = a
  right : names 1 = b
  outside : range names ⊆ supp G \ X
  cut : (cut G (range names)).card = 4
  inner : inside G (range names) = arcsOf names (core p q)

theorem exists_view {G : Finset (ℕ × ℕ)} {X : Finset ℕ} {a b : ℕ}
    (h : BetaRim G X (a,b)) : Nonempty (View G X a b) := by
  obtain ⟨s,r,t,g,hg,onRim,old,_,bound,inner⟩ := h
  rw [arcsOf_eq_ren] at onRim
  obtain ⟨e,mem,named⟩ := mem_ren.1 onRim
  obtain ⟨left,right⟩ := Prod.mk.inj named
  let A := (four s r true t true).toFinset
  obtain ⟨inj,memA,onto,p,q,eq⟩ := models s r t e (List.mem_toFinset.1 mem)
  let f : Fin 6 ↪ ℕ := ⟨g ∘ order s e,fun _ _ eq => inj _ _ (hg (memA _) (memA _) eq)⟩
  have sites : range f = supp (ren g A) := by
    ext v
    simp only [mem_range,supp_ren,Finset.mem_image]
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨order s e i,memA i,rfl⟩
    · rintro ⟨z,hz,rfl⟩
      obtain ⟨i,rfl⟩ := onto z hz
      exact ⟨i,rfl⟩
  have he : e ∈ A := by
    have check : ∀ s r t, (rim s).toFinset ⊆ (four s r true t true).toFinset := by decide +kernel
    exact check s r t mem
  rw [← named] at inner
  refine ⟨⟨f,p,q,left,right,sites ▸ old,sites ▸ bound,?_⟩⟩
  rw [sites,inner,← ren_erase hg he,← eq,ren_ren,arcsOf_eq_ren]
  rfl

end Seven.BetaChart
