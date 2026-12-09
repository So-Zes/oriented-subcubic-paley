module

public import Draft.Core.OverlapBank5
public import Draft.Core.OverlapBank6
public import Draft.Core.PentLimbTable
public import Draft.Core.OverlapRows0
public import Draft.Core.OverlapRows1
public import Draft.Core.OverlapRows2
public import Draft.Core.OverlapRows3
public import Draft.Core.OverlapRows4
public import Draft.Core.OverlapRows5
public import Draft.Core.OverlapRows6
public import Draft.Core.OverlapRows7
public import Draft.Core.OverlapRows8
public import Draft.Core.OverlapRows9
public import Draft.Core.OverlapRows10
public import Draft.Core.OverlapRows11
public import Draft.Core.OverlapRows12
public import Draft.Core.OverlapRows13
public import Draft.Core.OverlapRows14
public import Draft.Core.OverlapRows15
public import Draft.Core.OverlapRows16
public import Draft.Core.OverlapRows17
public import Draft.Core.OverlapRows18
public import Draft.Core.OverlapRows19
public import Draft.Core.OverlapRows20
public import Draft.Core.OverlapRows21
public import Draft.Core.OverlapRows22
public import Draft.Core.OverlapRows23
public import Draft.Core.OverlapRows24
public import Draft.Core.OverlapRows25
public import Draft.Core.OverlapRows26
public import Draft.Core.OverlapRows27
public import Draft.Core.OverlapRows28
public import Draft.Core.OverlapRows29
public import Draft.Core.OverlapRows30
public import Draft.Core.OverlapRows31

@[expose] public section

/-! The physical strategy covers every sign pair in each boundary layout. -/

namespace Seven.PentagonUnion.Overlap

set_option maxRecDepth 16000 in
private theorem product_eq (s t : Fin 128) : hubProducts (ThreeLimb.wideAt s) t = ext ThreeLimb.library s t := by
  have wide : ThreeLimb.library.wide = fun x a j =>
      (ThreeLimb.wideAt x)[ThreeLimb.hubIdx a j]?.getD 0 := rfl
  have dense : ThreeLimb.library.dense = fun x a j =>
      (ThreeLimb.denseAt x)[ThreeLimb.hubIdx a j]?.getD 0 := rfl
  rw [ext, wide, dense]
  rfl

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem all_covered (s t : Fin 128) : bothCovered s (ThreeLimb.wideAt s) t = true := by
  fin_cases s
  · exact covered0 t
  · exact covered1 t
  · exact covered2 t
  · exact covered3 t
  · exact covered4 t
  · exact covered5 t
  · exact covered6 t
  · exact covered7 t
  · exact covered8 t
  · exact covered9 t
  · exact covered10 t
  · exact covered11 t
  · exact covered12 t
  · exact covered13 t
  · exact covered14 t
  · exact covered15 t
  · exact covered16 t
  · exact covered17 t
  · exact covered18 t
  · exact covered19 t
  · exact covered20 t
  · exact covered21 t
  · exact covered22 t
  · exact covered23 t
  · exact covered24 t
  · exact covered25 t
  · exact covered26 t
  · exact covered27 t
  · exact covered28 t
  · exact covered29 t
  · exact covered30 t
  · exact covered31 t
  · exact covered32 t
  · exact covered33 t
  · exact covered34 t
  · exact covered35 t
  · exact covered36 t
  · exact covered37 t
  · exact covered38 t
  · exact covered39 t
  · exact covered40 t
  · exact covered41 t
  · exact covered42 t
  · exact covered43 t
  · exact covered44 t
  · exact covered45 t
  · exact covered46 t
  · exact covered47 t
  · exact covered48 t
  · exact covered49 t
  · exact covered50 t
  · exact covered51 t
  · exact covered52 t
  · exact covered53 t
  · exact covered54 t
  · exact covered55 t
  · exact covered56 t
  · exact covered57 t
  · exact covered58 t
  · exact covered59 t
  · exact covered60 t
  · exact covered61 t
  · exact covered62 t
  · exact covered63 t
  · exact covered64 t
  · exact covered65 t
  · exact covered66 t
  · exact covered67 t
  · exact covered68 t
  · exact covered69 t
  · exact covered70 t
  · exact covered71 t
  · exact covered72 t
  · exact covered73 t
  · exact covered74 t
  · exact covered75 t
  · exact covered76 t
  · exact covered77 t
  · exact covered78 t
  · exact covered79 t
  · exact covered80 t
  · exact covered81 t
  · exact covered82 t
  · exact covered83 t
  · exact covered84 t
  · exact covered85 t
  · exact covered86 t
  · exact covered87 t
  · exact covered88 t
  · exact covered89 t
  · exact covered90 t
  · exact covered91 t
  · exact covered92 t
  · exact covered93 t
  · exact covered94 t
  · exact covered95 t
  · exact covered96 t
  · exact covered97 t
  · exact covered98 t
  · exact covered99 t
  · exact covered100 t
  · exact covered101 t
  · exact covered102 t
  · exact covered103 t
  · exact covered104 t
  · exact covered105 t
  · exact covered106 t
  · exact covered107 t
  · exact covered108 t
  · exact covered109 t
  · exact covered110 t
  · exact covered111 t
  · exact covered112 t
  · exact covered113 t
  · exact covered114 t
  · exact covered115 t
  · exact covered116 t
  · exact covered117 t
  · exact covered118 t
  · exact covered119 t
  · exact covered120 t
  · exact covered121 t
  · exact covered122 t
  · exact covered123 t
  · exact covered124 t
  · exact covered125 t
  · exact covered126 t
  · exact covered127 t

theorem covers5 (s t : Fin 128) : let a := (Slots5.chosen s t).allowed
    a &&& ext ThreeLimb.library s t = a := by
  dsimp only
  rw [Slots5.chosen_word,← product_eq]
  exact beq_iff_eq.1 (Bool.and_eq_true_iff.1 (all_covered s t)).1

theorem covers6 (s t : Fin 128) : let a := (Slots6.chosen s t).allowed
    a &&& ext ThreeLimb.library s t = a := by
  dsimp only
  rw [Slots6.chosen_word,← product_eq]
  exact beq_iff_eq.1 (Bool.and_eq_true_iff.1 (all_covered s t)).2

end Seven.PentagonUnion.Overlap
