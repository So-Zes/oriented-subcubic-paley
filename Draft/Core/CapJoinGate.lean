module

public import Draft.Core.JoinColours
public import Draft.Core.JoinGates

@[expose] public section

/-! # Restoring a joined pair of tight caps in the original reduction

The open cluster uses the actual residual sign of each beta tip. If a
closing edge is present, both tips are cubic and its single mark is
included directly in the necklace relation.
-/

namespace Seven.EndGate

def OpenJoins : Prop :=
  ∀ (k k' : Kind) (s s' dir t t' : Bool) (e e' : Fin 6 → Elem) (w w' : Label),
    Tight k (fun i => (e i).cost) → Tight k' (fun i => (e' i).cost) →
    ∃ a b x y, PairRel k s e t w a b ∧ PairRel k' s' e' t' w' x y ∧ incident dir a x ∧ incident dir y b

def Necklaces : Prop :=
  ∀ (s s' dir forward : Bool) (e e' : Fin 6 → Elem) (closing : Elem), closing.cost≠2 →
    Tight .beta (fun i => (e i).cost) → Tight .beta (fun i => (e' i).cost) →
    ∃ a b z x y t, End .beta s e a b z ∧ End .beta s' e' x y t ∧
      incident dir a x ∧ incident dir y b ∧ closing.Side forward z t

end Seven.EndGate

namespace Seven.SquareChain.CapJoin

open Finset EndGate InducedClusters

variable {G S : ArcPin.ArcSet} {K X : Finset ℕ} (F : MoveFamily G K X) (J : CapJoin S)
    (o : Oriented G) (clean : NoGoodRun G K) (i : Index F.graph)
local notation "C" => cluster i
local notation "T" => F.gateShape o clean C

private theorem beta_choice {E : ArcPin.ArcSet} {a b : ℕ} (P : CapPlacement E a b) (sub : E ⊆ C)
    (legal : Oriented F.graph) (d : Subcubic G) (f : ℕ → Label) :
    ∃ s w, ∀ y t, P.long=true → GatePiece.tip (P.name 4) y t ∈ (T).pieces → t=s ∧ f y=w := by
  cases h : P.long with
  | false => exact ⟨false,0,fun _ _ yes => nomatch yes⟩
  | true =>
    obtain ⟨s,w,one⟩ := F.tip_choice o clean i legal d (P.name 4) f (P.lower sub (P.tip_mem h))
    exact ⟨s,w,fun y t _ => one y t⟩

theorem open_gate (shape : J.Labelled F) (table : OpenJoins) (eq : C=S) (d : Subcubic G)
    (legal : Oriented F.graph) (deg : Subcubic F.graph) (girth : Girth5 G)
    (off : ∀ m ∈ F.moves, m.firstSite ∉ supp S ∧ m.lastSite ∉ supp S) : F.GateRow o clean C := by
  have sub : S ⊆ C := eq.ge
  have live : (supp C).Nonempty := ⟨J.a,supp_mono (J.left_sub.trans sub) J.left.ports.1⟩
  apply F.row_of_edges o clean i legal d girth live
  intro f
  obtain ⟨s,w,L⟩ := beta_choice F o clean i J.left (J.left_sub.trans sub) legal d f
  obtain ⟨s',w',R⟩ := beta_choice F o clean i J.right (J.right_sub.trans sub) legal d f
  obtain ⟨a,b,x,y,⟨z,l,lt⟩,⟨t,r,rt⟩,p,q⟩ := table _ _ _ _ J.dir s s' _ _ w w' (shape.left f) (shape.right f)
  obtain ⟨P⟩ := J.overlay F f l r off
  refine ⟨P.c,fun v h => P.exterior v (eq ▸ h),fun e he => P.joined F J shape p q e (eq ▸ he),?_⟩
  intro v v' sign hit
  obtain ⟨inside,away,_⟩ := (F.tip_iff o clean C (subset i)).1 hit
  have remote : v' ∉ supp S := fun h => away (mem_union_left _ (eq.symm ▸ h))
  have eligible := F.tip_degree o clean i legal d hit
  obtain ⟨ll,atL⟩ | ⟨rr,atR⟩ := J.thin sub (legal.mono (subset i)) (deg.mono (subset i)) (eq ▸ inside) eligible
  · subst v
    obtain ⟨e,wv⟩ := L v' sign ll hit
    rw [e,P.left_tip ll,P.exterior _ remote,wv]
    simpa [Tip,kind,ll] using lt
  · subst v
    obtain ⟨e,wv⟩ := R v' sign rr hit
    rw [e,P.right_tip rr,P.exterior _ remote,wv]
    simpa [Tip,kind,rr] using rt

theorem necklace_gate (shape : J.Labelled F) (table : Necklaces) {e : ℕ × ℕ} (fresh : e ∉ S)
    (eq : C=insert e S) (span : supp C=supp S) (d : Subcubic G) (legal : Oriented F.graph)
    (deg : Subcubic F.graph) (girth : Girth5 G) (off : ∀ m ∈ F.moves, m.firstSite ∉ supp S ∧ m.lastSite ∉ supp S) :
    F.GateRow o clean C := by
  have oC := legal.mono (subset i)
  have dC := deg.mono (subset i)
  have sub : S ⊆ C := eq.symm ▸ subset_insert ..
  obtain ⟨ll,rr,ends⟩ := J.close_tips fresh eq span oC dC
  have orient : ∃ s : Bool, e=if s then (J.left.name 4,J.right.name 4) else (J.right.name 4,J.left.name 4) :=
    ends.elim (fun h => ⟨true,h⟩) (fun h => ⟨false,h⟩)
  obtain ⟨s,orient⟩ := orient
  have live : (supp C).Nonempty := ⟨J.a,supp_mono (J.left_sub.trans sub) J.left.ports.1⟩
  apply F.row_of_edges o clean i legal d girth live
  intro f
  have lk : kind J.left.long=.beta := by simp [kind,ll]
  have rk : kind J.right.long=.beta := by simp [kind,rr]
  obtain ⟨a,b,z,x,y,t,l,r,p,q,step⟩ := table _ _ J.dir s _ _ (F.label f e) (shape.no_extra_run F J fresh f)
    (lk ▸ shape.left f) (rk ▸ shape.right f)
  obtain ⟨P⟩ := J.overlay F f (lk.symm ▸ l) (rk.symm ▸ r) off
  refine ⟨P.c,fun v h => P.exterior v (span ▸ h),?_,?_⟩
  · intro edge he
    rw [eq,mem_insert] at he
    rcases he with rfl | old
    · apply (F.fits_piece (f:=f) (fun m hm => ⟨P.exterior _ (off m hm).1,P.exterior _ (off m hm).2⟩) edge).1
      cases s <;> simp only [Bool.false_eq_true,ite_false,ite_true] at orient <;>
        rw [orient] at step ⊢ <;> simpa [Elem.Side,P.left_tip ll,P.right_tip rr] using step
    · exact P.joined F J shape p q edge old
  · intro v v' s hit
    have here := ((F.tip_iff o clean C (subset i)).1 hit).1
    have full := J.closed_cubic fresh eq span oC dC here
    have upper := F.tip_degree o clean i legal d hit
    omega

end Seven.SquareChain.CapJoin
