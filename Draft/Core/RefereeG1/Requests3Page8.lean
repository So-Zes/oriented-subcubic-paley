module

public import Draft.Core.GatePublishedPlan
public import Draft.Parts.Tables.GateG1_41
public import Draft.Parts.Tables.GateG1_42

@[expose] public section

/-! # Published gate rows and their adjacent exterior requests -/

namespace Seven.GateG1.Requests3Page8

open GateSheet GateBits

def codes : List Nat := [195, 897, 2355, 501, 519, 1221, 2679, 1465, 1473, 1545, 1707, 4381, 4389, 4461, 4623, 73, 75, 801, 2259, 181, 183, 909, 2367, 505, 507, 1233, 2691, 1479, 1503, 1557, 1719, 4395, 4419, 4473, 4635, 217, 219, 945, 2403, 541]

theorem rows : ∀ w ∈ codes, Published.Row (stencil models[3]! w) := by
  simp only [codes, List.forall_mem_cons]
  exact ⟨
    Or.inl (PublishedFull.of_table (stencil models[3]! 195) P670 W670 B670
      (by decide +kernel) (by decide +kernel) rfl T670),
    Or.inl (PublishedFull.of_table (stencil models[3]! 897) P671 W671 B671
      (by decide +kernel) (by decide +kernel) rfl T671),
    Or.inl (PublishedFull.of_table (stencil models[3]! 2355) P672 W672 B672
      (by decide +kernel) (by decide +kernel) rfl T672),
    Or.inl (PublishedFull.of_table (stencil models[3]! 501) P673 W673 B673
      (by decide +kernel) (by decide +kernel) rfl T673),
    Published.Row.of_plan (stencil models[3]! 519) P674 W674 B674 S674
      (by decide +kernel) (by decide +kernel) T674 plan674 (by decide +kernel),
    Or.inl (PublishedFull.of_table (stencil models[3]! 1221) P675 W675 B675
      (by decide +kernel) (by decide +kernel) rfl T675),
    Or.inl (PublishedFull.of_table (stencil models[3]! 2679) P676 W676 B676
      (by decide +kernel) (by decide +kernel) rfl T676),
    Published.Row.of_plan (stencil models[3]! 1465) P677 W677 B677 S677
      (by decide +kernel) (by decide +kernel) T677 plan677 (by decide +kernel),
    Or.inl (PublishedFull.of_table (stencil models[3]! 1473) P678 W678 B678
      (by decide +kernel) (by decide +kernel) rfl T678),
    Or.inl (PublishedFull.of_table (stencil models[3]! 1545) P679 W679 B679
      (by decide +kernel) (by decide +kernel) rfl T679),
    Or.inl (PublishedFull.of_table (stencil models[3]! 1707) P680 W680 B680
      (by decide +kernel) (by decide +kernel) rfl T680),
    Or.inl (PublishedFull.of_table (stencil models[3]! 4381) P681 W681 B681
      (by decide +kernel) (by decide +kernel) rfl T681),
    Or.inl (PublishedFull.of_table (stencil models[3]! 4389) P682 W682 B682
      (by decide +kernel) (by decide +kernel) rfl T682),
    Or.inl (PublishedFull.of_table (stencil models[3]! 4461) P683 W683 B683
      (by decide +kernel) (by decide +kernel) rfl T683),
    Or.inl (PublishedFull.of_table (stencil models[3]! 4623) P684 W684 B684
      (by decide +kernel) (by decide +kernel) rfl T684),
    Or.inl (PublishedFull.of_table (stencil models[3]! 73) P685 W685 B685
      (by decide +kernel) (by decide +kernel) rfl T685),
    Or.inl (PublishedFull.of_table (stencil models[3]! 75) P686 W686 B686
      (by decide +kernel) (by decide +kernel) rfl T686),
    Or.inl (PublishedFull.of_table (stencil models[3]! 801) P687 W687 B687
      (by decide +kernel) (by decide +kernel) rfl T687),
    Or.inl (PublishedFull.of_table (stencil models[3]! 2259) P688 W688 B688
      (by decide +kernel) (by decide +kernel) rfl T688),
    Or.inl (PublishedFull.of_table (stencil models[3]! 181) P689 W689 B689
      (by decide +kernel) (by decide +kernel) rfl T689),
    Published.Row.of_plan (stencil models[3]! 183) P690 W690 B690 S690
      (by decide +kernel) (by decide +kernel) T690 plan690 (by decide +kernel),
    Published.Row.of_plan (stencil models[3]! 909) P691 W691 B691 S691
      (by decide +kernel) (by decide +kernel) T691 plan691 (by decide +kernel),
    Or.inl (PublishedFull.of_table (stencil models[3]! 2367) P692 W692 B692
      (by decide +kernel) (by decide +kernel) rfl T692),
    Or.inl (PublishedFull.of_table (stencil models[3]! 505) P693 W693 B693
      (by decide +kernel) (by decide +kernel) rfl T693),
    Published.Row.of_plan (stencil models[3]! 507) P694 W694 B694 S694
      (by decide +kernel) (by decide +kernel) T694 plan694 (by decide +kernel),
    Published.Row.of_plan (stencil models[3]! 1233) P695 W695 B695 S695
      (by decide +kernel) (by decide +kernel) T695 plan695 (by decide +kernel),
    Or.inl (PublishedFull.of_table (stencil models[3]! 2691) P696 W696 B696
      (by decide +kernel) (by decide +kernel) rfl T696),
    Published.Row.of_plan (stencil models[3]! 1479) P697 W697 B697 S697
      (by decide +kernel) (by decide +kernel) T697 plan697 (by decide +kernel),
    Or.inl (PublishedFull.of_table (stencil models[3]! 1503) P698 W698 B698
      (by decide +kernel) (by decide +kernel) rfl T698),
    Or.inl (PublishedFull.of_table (stencil models[3]! 1557) P699 W699 B699
      (by decide +kernel) (by decide +kernel) rfl T699),
    Published.Row.of_plan (stencil models[3]! 1719) P700 W700 B700 S700
      (by decide +kernel) (by decide +kernel) T700 plan700 (by decide +kernel),
    Published.Row.of_plan (stencil models[3]! 4395) P701 W701 B701 S701
      (by decide +kernel) (by decide +kernel) T701 plan701 (by decide +kernel),
    Or.inl (PublishedFull.of_table (stencil models[3]! 4419) P702 W702 B702
      (by decide +kernel) (by decide +kernel) rfl T702),
    Or.inl (PublishedFull.of_table (stencil models[3]! 4473) P703 W703 B703
      (by decide +kernel) (by decide +kernel) rfl T703),
    Published.Row.of_plan (stencil models[3]! 4635) P704 W704 B704 S704
      (by decide +kernel) (by decide +kernel) T704 plan704 (by decide +kernel),
    Or.inl (PublishedFull.of_table (stencil models[3]! 217) P705 W705 B705
      (by decide +kernel) (by decide +kernel) rfl T705),
    Published.Row.of_plan (stencil models[3]! 219) P706 W706 B706 S706
      (by decide +kernel) (by decide +kernel) T706 plan706 (by decide +kernel),
    Published.Row.of_plan (stencil models[3]! 945) P707 W707 B707 S707
      (by decide +kernel) (by decide +kernel) T707 plan707 (by decide +kernel),
    Or.inl (PublishedFull.of_table (stencil models[3]! 2403) P708 W708 B708
      (by decide +kernel) (by decide +kernel) rfl T708),
    Published.Row.of_plan (stencil models[3]! 541) P709 W709 B709 S709
      (by decide +kernel) (by decide +kernel) T709 plan709 (by decide +kernel),
    fun _ absent => by cases absent⟩

end Seven.GateG1.Requests3Page8
