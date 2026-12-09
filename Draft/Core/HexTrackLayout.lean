module

public import Draft.Core.HexTrackRing
public import Draft.Core.OppositeDrawing

@[expose] public section

/-!
# The hexagon joined to its alternating track

The graph-side inputs give the actual indexed route, its exact stars and
the first two arc signs. All remaining signs follow from purity, and
all twelve ring incidences come from the same opposite pair of runs.
-/

namespace Seven.OppositeMarks

open AlternatingPath

variable {G : Arcs} {K : Finset ℕ} {v p : Fin 6 → ℕ} {site port : ℕ → ℕ} {d : ℕ} {m : Mode} {k : Kind}

structure HexTrack (m : Mode) (k : Kind) (G : Arcs) (K : Finset ℕ) (v p : Fin 6 → ℕ) (d : ℕ)
    (site port : ℕ → ℕ) : Prop where
  hex : m.pentagon = false
  ring : OppositeRuns G K v p
  route : Seven.RouteIndex G K d site
  ports : RoutePorts G d site port (hexName v m.start.2) (hexName v m.finish.2)
  first : site 0 = hexName p m.start.2
  finalSite : site d = hexName p m.finish.2
  long : 2 ≤ d
  offAxes : ∀ a i, i ≤ d → site i ≠ hexBoundary m p a
  qSign : SArc G m.qOut (v 0) (p 0)
  rSign : SArc G m.rOut (v 3) (p 3)
  step : SArc G k.pathOut (site 0) (site 1)
  portSign : SArc G k.portOut (site 0) (port 0)
  finalPure : Pure G (site d)

private theorem end_sign (H : OppositeRuns G K v p) (clean : NoGoodRun G K) (m : Mode) (hex : m.pentagon = false) :
    SArc G m.endOut (hexName p m.finish.2) (hexName v m.finish.2) := by
  obtain ⟨a,_,c,e⟩ := H.rays clean
  cases m with
  | pent => contradiction
  | v2 => exact sarc_true.2 e
  | v1InIn | v1InOut | v1OutIn => exact sarc_false.2 c
  | leaf => exact sarc_false.2 a

theorem HexTrack.signs (T : HexTrack m k G K v p d site port) (o : Oriented G) (clean : NoGoodRun G K) :
    direction k d = m.endOut ∧ wires k site port d ⊆ G := by
  obtain ⟨path,ports,signed⟩ := AlternatingPath.RouteIndex.track_directions T.route o T.ports T.finalPure T.step T.portSign
  have cap := T.finalSite.symm ▸ end_sign T.ring clean m T.hex
  exact ⟨(signed d le_rfl (by have := T.long; omega) _ cap.nb).unique o cap,wires_subset path ports⟩

private theorem port_off (T : HexTrack m k G K v p d site port) (rimOut : ∀ j, v j ∉ K) :
    ∀ i ≤ d, ∀ j, port i ≠ v j := by
  intro i hi j eq
  have star := T.ports.star i hi
  have near : Nb G (v j) (site i) := eq ▸ star.nb₃.symm
  have inK := T.route.inside i hi
  have owner : site i = p j := by
    rcases ((T.ring.star j).nb _).1 near with hit | hit | hit
    · exact False.elim (rimOut _ (hit ▸ inK))
    · exact False.elim (rimOut _ (hit ▸ inK))
    · exact hit
  rcases hex_slots m T.hex j with at0 | atEnd | h | h | h | h
  · have zero := T.route.distinct i hi 0 (by omega) (owner.trans ((congrArg p at0).trans T.first.symm))
    apply star.ac
    simpa [prior,zero,hexName,at0] using eq.symm
  · have final := T.route.distinct i hi d le_rfl (owner.trans ((congrArg p atEnd).trans T.finalSite.symm))
    apply star.bc
    simpa [after,final,hexName,atEnd] using eq.symm
  · exact T.offAxes .q i hi (owner.trans (congrArg p h))
  · exact T.offAxes .r i hi (owner.trans (congrArg p h))
  · exact T.offAxes .z i hi (owner.trans (congrArg p h))
  · exact T.offAxes .h i hi (owner.trans (congrArg p h))

def HexTrack.layout (T : HexTrack m k G K v p d site port) (ctx : TreeContext G K) (cub : Subcubic G)
    (girth : Girth5 G) (clean : NoGoodRun G K) : Layout m k G := by
  have rimOut := (T.ring.outside ctx cub clean).1
  have portOff := port_off T rimOut
  have flow := T.signs ctx.oriented clean
  have six : m.length = 6 := by simp [Mode.length,T.hex]
  refine {
    d := d
    site := site
    port := port
    rim := hexName v
    boundary := hexBoundary m p
    long := T.long
    finalSign := flow.1
    distinct := T.route.distinct
    offPath := T.ports.outside
    rimDistinct := ?_
    rimOffPath := ?_
    boundaryOff := ?_
    cover := ?_ }
  · intro i hi j hj eq
    rw [six] at hi hj
    have indices := congrArg Fin.val (T.ring.injective eq)
    simpa [Fin.ofNat,Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hj] using indices
  · intro i hi
    constructor
    · intro bad
      obtain ⟨j,_,eq⟩ := mem_rimSet.1 bad
      exact rimOut _ (eq.symm ▸ T.route.inside i hi)
    · intro bad
      obtain ⟨j,_,eq⟩ := mem_rimSet.1 bad
      exact portOff i hi _ eq.symm
  · intro a
    constructor
    · intro bad
      obtain ⟨j,_,eq⟩ := mem_rimSet.1 bad
      exact T.ring.port_off_ring girth _ _ eq.symm
    · intro bad
      obtain ⟨i,hi,eq⟩ := mem_sites.1 bad
      exact T.offAxes a i hi eq
  · let W := wires k site port d ∪ hexLocal v p m.qOut m.rOut
    have sub : W ⊆ G := Finset.union_subset flow.2 (hex_subset T.ring clean T.qSign T.rSign)
    have cap (i : Fin 6) : Nb W (p i) (v i) := (hex_spoke (q := m.qOut) (r := m.rOut) i).nb.symm.mono
      Finset.subset_union_right
    have cover := cover_from_stars ctx.oriented sub (X := rimSet m (hexName v) ∪ sites site d) (by
      intro z hz u edge
      rcases Finset.mem_union.1 hz with ring | path
      · obtain ⟨j,_,eq⟩ := mem_rimSet.1 ring
        subst z
        exact (hex_local_star T.ring edge).mono Finset.subset_union_right
      · obtain ⟨i,hi,eq⟩ := mem_sites.1 path
        subst z
        exact cover_path_stars T.ports (k := k) Finset.subset_union_left
          (T.first.symm ▸ cap _) (T.finalSite.symm ▸ cap _) i hi edge)
    simpa only [W,hex_names m T.hex,T.first,T.finalSite,Finset.union_assoc] using cover

end Seven.OppositeMarks
