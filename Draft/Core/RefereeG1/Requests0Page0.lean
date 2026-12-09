module

public import Draft.Core.GatePublishedPlan
public import Draft.Parts.Tables.GateG1_00

@[expose] public section

/-! # Published gate rows and their adjacent exterior requests -/

namespace Seven.GateG1.Requests0Page0

open GateSheet GateBits

def codes : List Nat := [364, 284, 356, 362, 338, 365, 358, 124, 340, 366, 367, 292, 370, 130, 372, 373, 310, 388, 148, 390, 391, 436, 202, 418, 444, 445, 526, 598, 604, 580, 607, 287, 332, 359, 290, 293, 371, 308, 410, 437]

theorem rows : ∀ w ∈ codes, Published.Row (stencil models[0]! w) := by
  simp only [codes, List.forall_mem_cons]
  exact ⟨
    Or.inl (PublishedFull.of_table (stencil models[0]! 364) P0 W0 B0
      (by decide +kernel) (by decide +kernel) rfl T0),
    Or.inl (PublishedFull.of_table (stencil models[0]! 284) P1 W1 B1
      (by decide +kernel) (by decide +kernel) rfl T1),
    Published.Row.of_plan (stencil models[0]! 356) P2 W2 B2 S2
      (by decide +kernel) (by decide +kernel) T2 plan2 (by decide +kernel),
    Or.inl (PublishedFull.of_table (stencil models[0]! 362) P3 W3 B3
      (by decide +kernel) (by decide +kernel) rfl T3),
    Or.inl (PublishedFull.of_table (stencil models[0]! 338) P4 W4 B4
      (by decide +kernel) (by decide +kernel) rfl T4),
    Published.Row.of_plan (stencil models[0]! 365) P5 W5 B5 S5
      (by decide +kernel) (by decide +kernel) T5 plan5 (by decide +kernel),
    Or.inl (PublishedFull.of_table (stencil models[0]! 358) P6 W6 B6
      (by decide +kernel) (by decide +kernel) rfl T6),
    Or.inl (PublishedFull.of_table (stencil models[0]! 124) P7 W7 B7
      (by decide +kernel) (by decide +kernel) rfl T7),
    Or.inl (PublishedFull.of_table (stencil models[0]! 340) P8 W8 B8
      (by decide +kernel) (by decide +kernel) rfl T8),
    Or.inl (PublishedFull.of_table (stencil models[0]! 366) P9 W9 B9
      (by decide +kernel) (by decide +kernel) rfl T9),
    Or.inl (PublishedFull.of_table (stencil models[0]! 367) P10 W10 B10
      (by decide +kernel) (by decide +kernel) rfl T10),
    Or.inl (PublishedFull.of_table (stencil models[0]! 292) P11 W11 B11
      (by decide +kernel) (by decide +kernel) rfl T11),
    Or.inl (PublishedFull.of_table (stencil models[0]! 370) P12 W12 B12
      (by decide +kernel) (by decide +kernel) rfl T12),
    Or.inl (PublishedFull.of_table (stencil models[0]! 130) P13 W13 B13
      (by decide +kernel) (by decide +kernel) rfl T13),
    Or.inl (PublishedFull.of_table (stencil models[0]! 372) P14 W14 B14
      (by decide +kernel) (by decide +kernel) rfl T14),
    Or.inl (PublishedFull.of_table (stencil models[0]! 373) P15 W15 B15
      (by decide +kernel) (by decide +kernel) rfl T15),
    Or.inl (PublishedFull.of_table (stencil models[0]! 310) P16 W16 B16
      (by decide +kernel) (by decide +kernel) rfl T16),
    Or.inl (PublishedFull.of_table (stencil models[0]! 388) P17 W17 B17
      (by decide +kernel) (by decide +kernel) rfl T17),
    Or.inl (PublishedFull.of_table (stencil models[0]! 148) P18 W18 B18
      (by decide +kernel) (by decide +kernel) rfl T18),
    Or.inl (PublishedFull.of_table (stencil models[0]! 390) P19 W19 B19
      (by decide +kernel) (by decide +kernel) rfl T19),
    Or.inl (PublishedFull.of_table (stencil models[0]! 391) P20 W20 B20
      (by decide +kernel) (by decide +kernel) rfl T20),
    Or.inl (PublishedFull.of_table (stencil models[0]! 436) P21 W21 B21
      (by decide +kernel) (by decide +kernel) rfl T21),
    Or.inl (PublishedFull.of_table (stencil models[0]! 202) P22 W22 B22
      (by decide +kernel) (by decide +kernel) rfl T22),
    Or.inl (PublishedFull.of_table (stencil models[0]! 418) P23 W23 B23
      (by decide +kernel) (by decide +kernel) rfl T23),
    Or.inl (PublishedFull.of_table (stencil models[0]! 444) P24 W24 B24
      (by decide +kernel) (by decide +kernel) rfl T24),
    Or.inl (PublishedFull.of_table (stencil models[0]! 445) P25 W25 B25
      (by decide +kernel) (by decide +kernel) rfl T25),
    Or.inl (PublishedFull.of_table (stencil models[0]! 526) P26 W26 B26
      (by decide +kernel) (by decide +kernel) rfl T26),
    Published.Row.of_plan (stencil models[0]! 598) P27 W27 B27 S27
      (by decide +kernel) (by decide +kernel) T27 plan27 (by decide +kernel),
    Or.inl (PublishedFull.of_table (stencil models[0]! 604) P28 W28 B28
      (by decide +kernel) (by decide +kernel) rfl T28),
    Or.inl (PublishedFull.of_table (stencil models[0]! 580) P29 W29 B29
      (by decide +kernel) (by decide +kernel) rfl T29),
    Published.Row.of_plan (stencil models[0]! 607) P30 W30 B30 S30
      (by decide +kernel) (by decide +kernel) T30 plan30 (by decide +kernel),
    Or.inl (PublishedFull.of_table (stencil models[0]! 287) P31 W31 B31
      (by decide +kernel) (by decide +kernel) rfl T31),
    Or.inl (PublishedFull.of_table (stencil models[0]! 332) P32 W32 B32
      (by decide +kernel) (by decide +kernel) rfl T32),
    Or.inl (PublishedFull.of_table (stencil models[0]! 359) P33 W33 B33
      (by decide +kernel) (by decide +kernel) rfl T33),
    Or.inl (PublishedFull.of_table (stencil models[0]! 290) P34 W34 B34
      (by decide +kernel) (by decide +kernel) rfl T34),
    Or.inl (PublishedFull.of_table (stencil models[0]! 293) P35 W35 B35
      (by decide +kernel) (by decide +kernel) rfl T35),
    Or.inl (PublishedFull.of_table (stencil models[0]! 371) P36 W36 B36
      (by decide +kernel) (by decide +kernel) rfl T36),
    Or.inl (PublishedFull.of_table (stencil models[0]! 308) P37 W37 B37
      (by decide +kernel) (by decide +kernel) rfl T37),
    Or.inl (PublishedFull.of_table (stencil models[0]! 410) P38 W38 B38
      (by decide +kernel) (by decide +kernel) rfl T38),
    Or.inl (PublishedFull.of_table (stencil models[0]! 437) P39 W39 B39
      (by decide +kernel) (by decide +kernel) rfl T39),
    fun _ absent => by cases absent⟩

end Seven.GateG1.Requests0Page0
