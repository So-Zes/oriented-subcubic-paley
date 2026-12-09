module

public import Draft.Core.SquareChainTable
public import Draft.Core.EndPieces
public import Draft.Parts.Arcs.Patch

@[expose] public section

/-!
# Maps of a sequence of joined squares

The left and right free pairs may be presented in either order. A new
square attaches along two oppositely directed arcs at the right free pair.
The seven-state table supplies compatible colours at the intermediate pairs.
-/

namespace Seven.SquareChain

def links (s : Bool) (p q u v : ℕ) : Finset (ℕ × ℕ) :=
  if s then {(p,u),(v,q)} else {(u,p),(q,v)}

inductive Word : Fin 7 → Finset (ℕ × ℕ) → ℕ → ℕ → ℕ → ℕ → Prop
  | one (s : Bool) {a b c d : ℕ} (names : [a,b,c,d].Nodup) :
      Word (base s) (Seven.square s a b c d) a b c d
  | add {n A a b p q} (word : Word n A a b p q) (s t : Bool) {u v c d}
      (fresh : ∀ w ∈ [u,v,c,d], w ∉ supp A) (names : [u,v,c,d].Nodup) :
      Word (next n t) (A ∪ links s p q u v ∪ Seven.square t u v c d) a b c d
  | swapL {n A a b c d} (word : Word n A a b c d) : Word n A b a c d
  | swapR {n A a b c d} (word : Word n A a b c d) : Word n A a b d c

theorem Word.sites {n A a b c d} (h : Word n A a b c d) :
    a ∈ supp A ∧ b ∈ supp A ∧ c ∈ supp A ∧ d ∈ supp A := by
  induction h with
  | one s names => simp only [ChainEnds.square_sites]; tauto
  | add h s t fresh names ih =>
    simp only [supp_union,Finset.mem_union,ChainEnds.square_sites]
    tauto
  | swapL h ih => exact ⟨ih.2.1,ih.1,ih.2.2⟩
  | swapR h ih => exact ⟨ih.1,ih.2.1,ih.2.2.2,ih.2.2.1⟩

theorem Word.small_state {n A a b c d} (h : Word n A a b c d) (small : n.val < 2) :
    (supp A).card = 4 := by
  induction h with
  | @one s a b c d names =>
    have verts : supp (Seven.square s a b c d) = {a,b,c,d} := by
      ext w
      simp only [ChainEnds.square_sites,Finset.mem_insert,Finset.mem_singleton]
    have dist : (a ≠ b ∧ a ≠ c ∧ a ≠ d) ∧ (b ≠ c ∧ b ≠ d) ∧ c ≠ d := by
      simpa [List.nodup_cons,not_or] using names
    obtain ⟨⟨ab,ac,ad⟩,⟨bc,bd⟩,cd⟩ := dist
    rw [verts]
    simp [ab,ac,ad,bc,bd,cd]
  | @add n A a b p q h s t u v c d fresh names ih =>
    exact (Nat.not_lt_of_ge (next_large n t) small).elim
  | swapL h ih => exact ih small
  | swapR h ih => exact ih small

private def put4 (f : ℕ → Fin 7) (a b c d : ℕ) (x y p q : Fin 7) (v : ℕ) : Fin 7 :=
  if v = a then x else if v = b then y else if v = c then p else if v = d then q else f v

private theorem put_vals (f : ℕ → Fin 7) {a b c d : ℕ} (names : [a,b,c,d].Nodup) (x y p q : Fin 7) :
    let g := put4 f a b c d x y p q
    g a = x ∧ g b = y ∧ g c = p ∧ g d = q := by
  have distinct : (a ≠ b ∧ a ≠ c ∧ a ≠ d) ∧ (b ≠ c ∧ b ≠ d) ∧ c ≠ d := by
    simpa [List.nodup_cons,not_or] using names
  obtain ⟨⟨ab,ac,ad⟩,⟨bc,bd⟩,cd⟩ := distinct
  simp [put4,ab.symm,ac.symm,ad.symm,bc.symm,bd.symm,cd.symm]

private theorem put_keeps (f : ℕ → Fin 7) {A : Finset (ℕ × ℕ)} {a b c d v : ℕ}
    (fresh : ∀ w ∈ [a,b,c,d], w ∉ supp A) (hv : v ∈ supp A) (x y p q : Fin 7) :
    put4 f a b c d x y p q v = f v := by
  have free : ∀ w ∈ [a,b,c,d], v ≠ w := fun w hw eq => fresh w hw (eq ▸ hv)
  simp [put4,free a (by simp),free b (by simp),free c (by simp),free d (by simp)]

private theorem qmap_square {s : Bool} {a b c d : ℕ} {f : ℕ → Fin 7} :
    QMap (Seven.square s a b c d) f ↔ incident s (f a) (f c) ∧ incident s (f a) (f d) ∧
      incident s (f b) (f c) ∧ incident s (f b) (f d) := by
  cases s <;> simp [Seven.square,and_left_comm]

private theorem qmap_links {s : Bool} {a b c d : ℕ} {f : ℕ → Fin 7} :
    QMap (links s a b c d) f ↔ incident s (f a) (f c) ∧ incident (!s) (f b) (f d) := by
  cases s <;> simp [links]

theorem Word.colour {n A a b c d} (chain : Word n A a b c d) {x y p q : Fin 7}
    (hit : has (state n) x y p q = true) :
    ∃ f, QMap A f ∧ f a = x ∧ f b = y ∧ f c = p ∧ f d = q := by
  induction chain generalizing x y p q with
  | @one s a b c d names =>
    let f := put4 (fun _ => 0) a b c d x y p q
    have ⟨fa,fb,fc,fd⟩ := put_vals (fun _ => 0) names x y p q
    refine ⟨f,qmap_square.2 ?_,fa,fb,fc,fd⟩
    simpa only [f,fa,fb,fc,fd] using base_edges hit
  | @add n A a b i j h s t u v c d fresh names ih =>
    obtain ⟨iCol,jCol,oldBits,newBits⟩ := step n s t hit
    obtain ⟨uCol,vCol,iu,jv,uc,ud,vc,vd⟩ := tail_edges newBits
    obtain ⟨f,map,fa,fb,fi,fj⟩ := ih oldBits
    let g := put4 f u v c d uCol vCol p q
    have ⟨gu,gv,gc,gd⟩ := put_vals f names uCol vCol p q
    change g u = uCol at gu
    change g v = vCol at gv
    change g c = p at gc
    change g d = q at gd
    have keep (w) (hw : w ∈ supp A) : g w = f w := put_keeps f fresh hw _ _ _ _
    have gi := (keep i h.sites.2.2.1).trans fi
    have gj := (keep j h.sites.2.2.2).trans fj
    refine ⟨g,qmap_union.2 ⟨qmap_union.2 ⟨map.congr keep,qmap_links.2 ?_⟩,qmap_square.2 ?_⟩,
      (keep a h.sites.1).trans fa,(keep b h.sites.2.1).trans fb,gc,gd⟩
    · rw [gi,gu,gj,gv]
      exact ⟨iu,jv⟩
    · rw [gu,gv,gc,gd]
      exact ⟨uc,ud,vc,vd⟩
  | swapL h ih =>
    obtain ⟨f,m,b,a,c,d⟩ := ih ((swap_left _ x y p q).trans hit)
    exact ⟨f,m,a,b,c,d⟩
  | swapR h ih =>
    obtain ⟨f,m,a,b,d,c⟩ := ih ((swap_right _ x y p q).trans hit)
    exact ⟨f,m,a,b,c,d⟩

end Seven.SquareChain
