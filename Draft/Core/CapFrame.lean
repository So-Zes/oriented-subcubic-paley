module

public import Draft.Core.CapNames
public import Draft.Core.PinPullback

@[expose] public section

/-! # The two hubs and three limbs of a cap

Two spokes run through the free pair. An alpha or gamma end closes the
hubs by a single arc, and a beta end closes them through its third
vertex. Every edge incident with a free-pair vertex is accounted for
once its outward joining neighbour has been supplied.
-/

namespace Seven

open Finset ChainEnds

structure CapFrame (E : ArcPin.ArcSet) where
  x : ℕ
  y : ℕ
  a : ℕ
  b : ℕ
  t : ℕ
  names : [x,y,a,b,t].Nodup
  long : Bool
  xa : Nb E x a
  ay : Nb E a y
  xb : Nb E x b
  by_ : Nb E b y
  last : if long then Nb E x t ∧ Nb E t y else Nb E x y

/-- The numbering of the two hubs, the two free ports, and the possible third limb. -/
def Bounded.Cap.frame (cap : Bounded.Cap) (g : Fin 5 → ℕ) (ig : Function.Injective g) :
    CapFrame (ren g cap.arcs) := by
  have send {C : Finset (Fin 5 × Fin 5)} {i j : Fin 5} (e : Nb C i j) : Nb (ren g C) (g i) (g j) :=
    e.imp (fun arc => map_mem_ren arc) (fun arc => map_mem_ren arc)
  rcases cap with _ | ⟨s,r,l⟩
  · have nd : ([2,3,0,1,4] : List (Fin 5)).Nodup := by decide
    refine ⟨g 2,g 3,g 0,g 1,g 4,by simpa using nd.map ig,false,send ?_,send ?_,send ?_,send ?_,send ?_⟩
    all_goals decide +kernel
  · have nd : ([0,1,2,3,4] : List (Fin 5)).Nodup := by decide
    refine ⟨g 0,g 1,g 2,g 3,g 4,by simpa using nd.map ig,l,send ?_,send ?_,send ?_,send ?_,?_⟩
    · cases s <;> cases r <;> cases l <;> decide +kernel
    · cases s <;> cases r <;> cases l <;> decide +kernel
    · cases s <;> cases r <;> cases l <;> decide +kernel
    · cases s <;> cases r <;> cases l <;> decide +kernel
    · cases l with
      | false => exact send (by cases s <;> cases r <;> decide +kernel)
      | true => exact ⟨send (by cases s <;> cases r <;> decide +kernel),send (by cases s <;> cases r <;> decide +kernel)⟩

theorem Bounded.Cap.ports (c : Bounded.Cap) (g : Fin 5 → ℕ) (ig : Function.Injective g) :
    (c.frame g ig).a=g c.first ∧ (c.frame g ig).b=g c.second := by cases c <;> exact ⟨rfl,rfl⟩

theorem EndPiece.cap_frame {E : ArcPin.ArcSet} {a b : ℕ} (end' : EndPiece E a b) :
    ∃ C : CapFrame E, C.a=a ∧ C.b=b := by
  obtain ⟨cap,g,ig,eq,da,db⟩ := Bounded.cap_copy end'
  subst E
  exact ⟨cap.frame g ig,(cap.ports g ig).1.trans da,(cap.ports g ig).2.trans db⟩

namespace CapFrame

variable {E C : ArcPin.ArcSet} (F : CapFrame E)

/-- Cubic stars at the free pair; the joining neighbours lie beyond this cap. -/
def Exposed (C : ArcPin.ArcSet) :=
  ∃ p q, p ∉ supp E ∧ q ∉ supp E ∧ Nb C F.a p ∧ Nb C F.b q

theorem star_ports (sub : E ⊆ C) (o : Oriented C) (d : Subcubic C) (open' : F.Exposed C) :
    ∃ p q, p ∉ supp E ∧ q ∉ supp E ∧ Star C F.a F.x F.y p ∧ Star C F.b F.x F.y q := by
  obtain ⟨p,q,remoteP,remoteQ,ap,bq⟩ := open'
  have xy : F.x≠F.y := fun e => (List.nodup_cons.1 F.names).1 (by simp [e])
  have distinct {z t} (on : z ∈ supp E) (off : t ∉ supp E) : z≠t := fun eq => off (eq ▸ on)
  exact ⟨p,q,remoteP,remoteQ,
    star_of_three o (d _) xy (distinct F.xa.left_mem remoteP) (distinct F.ay.right_mem remoteP)
      (F.xa.symm.mono sub) (F.ay.mono sub) ap,
    star_of_three o (d _) xy (distinct F.xb.left_mem remoteQ) (distinct F.by_.right_mem remoteQ)
      (F.xb.symm.mono sub) (F.by_.mono sub) bq⟩

end CapFrame
end Seven
