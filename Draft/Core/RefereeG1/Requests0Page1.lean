module

public import Draft.Core.GatePublishedPlan
public import Draft.Parts.Tables.GateG1_00
public import Draft.Parts.Tables.GateG1_01
public import Draft.Parts.Tables.GateG1_02
public import Draft.Parts.Tables.GateG1_03

@[expose] public section

/-! # Published gate rows and their adjacent exterior requests -/

namespace Seven.GateG1.Requests0Page1

open GateSheet GateBits

def codes : List Nat := [443, 518, 524, 596, 295, 132, 133, 349, 375, 376, 313, 385, 196, 412, 438, 439, 178, 204, 420, 205, 421, 447, 448, 529, 574, 601, 316, 76, 318, 319, 154, 396, 397, 451, 210, 211, 427, 453, 454, 532]

theorem rows : ∀ w ∈ codes, Published.Row (stencil models[0]! w) := by
  simp only [codes, List.forall_mem_cons]
  exact ⟨
    Or.inl (PublishedFull.of_table (stencil models[0]! 443) P40 W40 B40
      (by decide +kernel) (by decide +kernel) rfl T40),
    Or.inl (PublishedFull.of_table (stencil models[0]! 518) P41 W41 B41
      (by decide +kernel) (by decide +kernel) rfl T41),
    Or.inl (PublishedFull.of_table (stencil models[0]! 524) P42 W42 B42
      (by decide +kernel) (by decide +kernel) rfl T42),
    Or.inl (PublishedFull.of_table (stencil models[0]! 596) P43 W43 B43
      (by decide +kernel) (by decide +kernel) rfl T43),
    Or.inl (PublishedFull.of_table (stencil models[0]! 295) P44 W44 B44
      (by decide +kernel) (by decide +kernel) rfl T44),
    Or.inl (PublishedFull.of_table (stencil models[0]! 132) P45 W45 B45
      (by decide +kernel) (by decide +kernel) rfl T45),
    Or.inl (PublishedFull.of_table (stencil models[0]! 133) P46 W46 B46
      (by decide +kernel) (by decide +kernel) rfl T46),
    Or.inl (PublishedFull.of_table (stencil models[0]! 349) P47 W47 B47
      (by decide +kernel) (by decide +kernel) rfl T47),
    Or.inl (PublishedFull.of_table (stencil models[0]! 375) P48 W48 B48
      (by decide +kernel) (by decide +kernel) rfl T48),
    Published.Row.of_plan (stencil models[0]! 376) P49 W49 B49 S49
      (by decide +kernel) (by decide +kernel) T49 plan49 (by decide +kernel),
    Or.inl (PublishedFull.of_table (stencil models[0]! 313) P50 W50 B50
      (by decide +kernel) (by decide +kernel) rfl T50),
    Or.inl (PublishedFull.of_table (stencil models[0]! 385) P51 W51 B51
      (by decide +kernel) (by decide +kernel) rfl T51),
    Or.inl (PublishedFull.of_table (stencil models[0]! 196) P52 W52 B52
      (by decide +kernel) (by decide +kernel) rfl T52),
    Or.inl (PublishedFull.of_table (stencil models[0]! 412) P53 W53 B53
      (by decide +kernel) (by decide +kernel) rfl T53),
    Or.inl (PublishedFull.of_table (stencil models[0]! 438) P54 W54 B54
      (by decide +kernel) (by decide +kernel) rfl T54),
    Or.inl (PublishedFull.of_table (stencil models[0]! 439) P55 W55 B55
      (by decide +kernel) (by decide +kernel) rfl T55),
    Or.inl (PublishedFull.of_table (stencil models[0]! 178) P56 W56 B56
      (by decide +kernel) (by decide +kernel) rfl T56),
    Or.inl (PublishedFull.of_table (stencil models[0]! 204) P57 W57 B57
      (by decide +kernel) (by decide +kernel) rfl T57),
    Or.inl (PublishedFull.of_table (stencil models[0]! 420) P58 W58 B58
      (by decide +kernel) (by decide +kernel) rfl T58),
    Or.inl (PublishedFull.of_table (stencil models[0]! 205) P59 W59 B59
      (by decide +kernel) (by decide +kernel) rfl T59),
    Or.inl (PublishedFull.of_table (stencil models[0]! 421) P60 W60 B60
      (by decide +kernel) (by decide +kernel) rfl T60),
    Or.inl (PublishedFull.of_table (stencil models[0]! 447) P61 W61 B61
      (by decide +kernel) (by decide +kernel) rfl T61),
    Or.inl (PublishedFull.of_table (stencil models[0]! 448) P62 W62 B62
      (by decide +kernel) (by decide +kernel) rfl T62),
    Or.inl (PublishedFull.of_table (stencil models[0]! 529) P63 W63 B63
      (by decide +kernel) (by decide +kernel) rfl T63),
    Or.inl (PublishedFull.of_table (stencil models[0]! 574) P64 W64 B64
      (by decide +kernel) (by decide +kernel) rfl T64),
    Or.inl (PublishedFull.of_table (stencil models[0]! 601) P65 W65 B65
      (by decide +kernel) (by decide +kernel) rfl T65),
    Or.inl (PublishedFull.of_table (stencil models[0]! 316) P66 W66 B66
      (by decide +kernel) (by decide +kernel) rfl T66),
    Or.inl (PublishedFull.of_table (stencil models[0]! 76) P67 W67 B67
      (by decide +kernel) (by decide +kernel) rfl T67),
    Or.inl (PublishedFull.of_table (stencil models[0]! 318) P68 W68 B68
      (by decide +kernel) (by decide +kernel) rfl T68),
    Or.inl (PublishedFull.of_table (stencil models[0]! 319) P69 W69 B69
      (by decide +kernel) (by decide +kernel) rfl T69),
    Or.inl (PublishedFull.of_table (stencil models[0]! 154) P70 W70 B70
      (by decide +kernel) (by decide +kernel) rfl T70),
    Or.inl (PublishedFull.of_table (stencil models[0]! 396) P71 W71 B71
      (by decide +kernel) (by decide +kernel) rfl T71),
    Or.inl (PublishedFull.of_table (stencil models[0]! 397) P72 W72 B72
      (by decide +kernel) (by decide +kernel) rfl T72),
    Or.inl (PublishedFull.of_table (stencil models[0]! 451) P73 W73 B73
      (by decide +kernel) (by decide +kernel) rfl T73),
    Or.inl (PublishedFull.of_table (stencil models[0]! 210) P74 W74 B74
      (by decide +kernel) (by decide +kernel) rfl T74),
    Or.inl (PublishedFull.of_table (stencil models[0]! 211) P75 W75 B75
      (by decide +kernel) (by decide +kernel) rfl T75),
    Or.inl (PublishedFull.of_table (stencil models[0]! 427) P76 W76 B76
      (by decide +kernel) (by decide +kernel) rfl T76),
    Or.inl (PublishedFull.of_table (stencil models[0]! 453) P77 W77 B77
      (by decide +kernel) (by decide +kernel) rfl T77),
    Published.Row.of_plan (stencil models[0]! 454) P78 W78 B78 S78
      (by decide +kernel) (by decide +kernel) T78 plan78 (by decide +kernel),
    Or.inl (PublishedFull.of_table (stencil models[0]! 532) P79 W79 B79
      (by decide +kernel) (by decide +kernel) rfl T79),
    fun _ absent => by cases absent⟩

end Seven.GateG1.Requests0Page1
