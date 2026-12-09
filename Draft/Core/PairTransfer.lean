module

public import Draft.Core.PairTable

@[expose] public section

/-!
# Transporting the two-arc check to an actual shore

Distinctness is needed only for vertices in the model. In particular, a
six-vertex prism can be represented by a map from eight names even when
the two unused names coincide with active names.
-/

namespace Seven
namespace PairTable

variable {V W : Type*} [DecidableEq V] [DecidableEq W]

def Sends (g : V → W) (S : Finset (V × V)) (B : Finset (W × W)) : Prop :=
  ∀ p ∈ S, (g p.1, g p.2) ∈ B

omit [DecidableEq V] [DecidableEq W] in
theorem Sends.nb {g : V → W} {S B} (h : Sends g S B) {x y : V} (k : Nb S x y) :
    Nb B (g x) (g y) := k.imp (h (x,y)) (h (y,x))

omit [DecidableEq W] in
theorem Sends.pull_girth {g : V → W} {S B} (h : Sends g S B)
    (inj : Set.InjOn g ↑(supp S)) (girth : Girth5 B) : Girth5 S := by
  constructor
  · intro a b c ab bc ac
    exact girth.three _ _ _ (h.nb ab) (h.nb bc) (h.nb ac)
  · intro a b c d ne ne' ab bc cd da
    exact girth.four _ _ _ _ (fun eq => ne (inj ab.left_mem cd.left_mem eq))
      (fun eq => ne' (inj bc.left_mem da.left_mem eq)) (h.nb ab) (h.nb bc) (h.nb cd) (h.nb da)

omit [DecidableEq V] [DecidableEq W] in
theorem Sends.refuses {g : V → W} {S B} (h : Sends g S B) {e f : V × V} (r : Refuses S e f) :
    Refuses B (g e.1, g e.2) (g f.1, g f.2) := by
  rcases r with ⟨a,b⟩ | ⟨a,b,c⟩ | ⟨a,b,c⟩
  · exact Or.inl ⟨h _ a, h _ b⟩
  · exact Or.inr (Or.inl ⟨h _ a, h _ b, h _ c⟩)
  · exact Or.inr (Or.inr ⟨h _ a, h _ b, h _ c⟩)

omit [DecidableEq V] in
theorem Refuses.mono {S B : Finset (V × V)} {e f : V × V} (s : S ⊆ B) (h : Refuses S e f) :
    Refuses B e f := by
  rcases h with ⟨a,b⟩ | ⟨a,b,c⟩ | ⟨a,b,c⟩
  · exact Or.inl ⟨s a,s b⟩
  · exact Or.inr (Or.inl ⟨s a,s b,s c⟩)
  · exact Or.inr (Or.inr ⟨s a,s b,s c⟩)

theorem mem_copy {g : Fin 8 → V} {l : List Edge} {e : V × V} :
    e ∈ arcsOf g l ↔ ∃ p ∈ l, (g p.1,g p.2) = e := by simp [arcsOf]

omit [DecidableEq V] in
theorem inj_edge {g : Fin 8 → V} {l : List Edge}
    (inj : Set.InjOn g ↑(supp l.toFinset)) {p q : Edge} (hp : p ∈ l) (hq : q ∈ l)
    (eq : (g p.1,g p.2) = (g q.1,g q.2)) : p = q := by
  have h := List.mem_toFinset.2 hp
  have k := List.mem_toFinset.2 hq
  exact Prod.ext (inj (fst_mem_supp h) (fst_mem_supp k) (Prod.mk.inj eq).1)
    (inj (snd_mem_supp h) (snd_mem_supp k) (Prod.mk.inj eq).2)

theorem sends_trim {g : Fin 8 → V} {l : List Edge} {B : Finset (V × V)} {p q : Edge}
    (inj : Set.InjOn g ↑(supp l.toFinset)) (hp : p ∈ l) (hq : q ∈ l)
    (sub : arcsOf g l ⊆ insert (g p.1,g p.2) (insert (g q.1,g q.2) B)) :
    Sends g (trim l p q).toFinset B := by
  intro t ht
  obtain ⟨tq, tp, hl⟩ := (show t ≠ q ∧ t ≠ p ∧ t ∈ l from by simpa [trim_eq] using ht)
  have inJ := sub (mem_copy.2 ⟨t, hl, rfl⟩)
  rcases Finset.mem_insert.1 inJ with e | h'
  · exact False.elim (tp (inj_edge inj hl hp e))
  rcases Finset.mem_insert.1 h' with e | h'
  · exact False.elim (tq (inj_edge inj hl hq e))
  · exact h'

/-- The finite alternatives leave exactly the crossed or nested directed arcs
in a girth-five remainder. Both new arcs belong to this obstruction. -/
theorem copy_refuses {g : Fin 8 → V} {l : List Edge} {B : Finset (V × V)} {e f : V × V}
    (ok : check l = true) (inj : Set.InjOn g ↑(supp l.toFinset)) (girth : Girth5 B)
    (sub : arcsOf g l ⊆ insert e (insert f B))
    (he : e ∈ arcsOf g l) (hf : f ∈ arcsOf g l) (apart : Apart e f) : Refuses B e f := by
  obtain ⟨p, hp, rfl⟩ := mem_copy.1 he
  obtain ⟨q, hq, rfl⟩ := mem_copy.1 hf
  have ij : Apart p q := by
    obtain ⟨a,b,c,d⟩ := apart
    exact ⟨fun k => a (congrArg g k), fun k => b (congrArg g k),
      fun k => c (congrArg g k), fun k => d (congrArg g k)⟩
  let old := (l.toFinset.erase p).erase q
  have send : Sends g old B := by simpa only [trim_eq] using sends_trim inj hp hq sub
  have le : old ⊆ l.toFinset := (Finset.erase_subset ..).trans (Finset.erase_subset ..)
  have gi := send.pull_girth (inj.mono (by exact_mod_cast supp_mono le)) girth
  exact send.refuses ((check_sound ok hp hq ij).resolve_left (fun neg => neg gi))

/-- A cubic subgraph of a subcubic arc set includes every ambient arc at its
vertices. The proof also applies to a hypothetical additional opposite arc. -/
theorem cubic_full_at {A S : Finset (V × V)} (c : ∀ v ∈ supp S, deg S v = 3)
    (sub : S ⊆ A) (d : Subcubic A) {p : V × V} (hp : p ∈ A)
    (touch : p.1 ∈ supp S ∨ p.2 ∈ supp S) : p ∈ S := by
  rcases p with ⟨u,v⟩
  by_contra new
  have le : insert (u,v) S ⊆ A := Finset.insert_subset hp sub
  rcases touch with h | h
  · have k := (deg_mono le u).trans (d u)
    rw [deg_insert new, c _ h] at k
    simp at k
  · have k := (deg_mono le v).trans (d v)
    rw [deg_insert new, c _ h] at k
    simp at k

end PairTable
end Seven
