module

public import Draft.Core.GatePublishedFull
public import Draft.Parts.Tables.GateG1_46

@[expose] public section

/-! # Published coverage for unrestricted numbered gate rows -/

namespace Seven.GateG1.Full8Page1

open GateSheet GateBits

def codes : List Nat := [6918, 7404, 7620, 370, 856, 2314, 6688, 372, 858, 2316, 6690, 1074, 2532, 3018, 7392, 8850, 1098, 1099, 2556, 2557, 6931, 3042, 3043, 7416, 7417, 8874, 8875, 3258, 9576, 148, 2326, 6700, 2332, 6706, 8884, 391, 876, 877, 2334, 2335, 6708, 6709, 1111, 2569]

theorem rows : ∀ w ∈ codes, PublishedFull (stencil models[8]! w) := by
  simp only [codes, List.forall_mem_cons]
  exact ⟨
    PublishedFull.of_table (stencil models[8]! 6918) P857 W857 B857
      (by decide +kernel) (by decide +kernel) rfl T857,
    PublishedFull.of_table (stencil models[8]! 7404) P858 W858 B858
      (by decide +kernel) (by decide +kernel) rfl T858,
    PublishedFull.of_table (stencil models[8]! 7620) P859 W859 B859
      (by decide +kernel) (by decide +kernel) rfl T859,
    PublishedFull.of_table (stencil models[8]! 370) P860 W860 B860
      (by decide +kernel) (by decide +kernel) rfl T860,
    PublishedFull.of_table (stencil models[8]! 856) P861 W861 B861
      (by decide +kernel) (by decide +kernel) rfl T861,
    PublishedFull.of_table (stencil models[8]! 2314) P862 W862 B862
      (by decide +kernel) (by decide +kernel) rfl T862,
    PublishedFull.of_table (stencil models[8]! 6688) P863 W863 B863
      (by decide +kernel) (by decide +kernel) rfl T863,
    PublishedFull.of_table (stencil models[8]! 372) P864 W864 B864
      (by decide +kernel) (by decide +kernel) rfl T864,
    PublishedFull.of_table (stencil models[8]! 858) P865 W865 B865
      (by decide +kernel) (by decide +kernel) rfl T865,
    PublishedFull.of_table (stencil models[8]! 2316) P866 W866 B866
      (by decide +kernel) (by decide +kernel) rfl T866,
    PublishedFull.of_table (stencil models[8]! 6690) P867 W867 B867
      (by decide +kernel) (by decide +kernel) rfl T867,
    PublishedFull.of_table (stencil models[8]! 1074) P868 W868 B868
      (by decide +kernel) (by decide +kernel) rfl T868,
    PublishedFull.of_table (stencil models[8]! 2532) P869 W869 B869
      (by decide +kernel) (by decide +kernel) rfl T869,
    PublishedFull.of_table (stencil models[8]! 3018) P870 W870 B870
      (by decide +kernel) (by decide +kernel) rfl T870,
    PublishedFull.of_table (stencil models[8]! 7392) P871 W871 B871
      (by decide +kernel) (by decide +kernel) rfl T871,
    PublishedFull.of_table (stencil models[8]! 8850) P872 W872 B872
      (by decide +kernel) (by decide +kernel) rfl T872,
    PublishedFull.of_table (stencil models[8]! 1098) P873 W873 B873
      (by decide +kernel) (by decide +kernel) rfl T873,
    PublishedFull.of_table (stencil models[8]! 1099) P874 W874 B874
      (by decide +kernel) (by decide +kernel) rfl T874,
    PublishedFull.of_table (stencil models[8]! 2556) P875 W875 B875
      (by decide +kernel) (by decide +kernel) rfl T875,
    PublishedFull.of_table (stencil models[8]! 2557) P876 W876 B876
      (by decide +kernel) (by decide +kernel) rfl T876,
    PublishedFull.of_table (stencil models[8]! 6931) P877 W877 B877
      (by decide +kernel) (by decide +kernel) rfl T877,
    PublishedFull.of_table (stencil models[8]! 3042) P878 W878 B878
      (by decide +kernel) (by decide +kernel) rfl T878,
    PublishedFull.of_table (stencil models[8]! 3043) P879 W879 B879
      (by decide +kernel) (by decide +kernel) rfl T879,
    PublishedFull.of_table (stencil models[8]! 7416) P880 W880 B880
      (by decide +kernel) (by decide +kernel) rfl T880,
    PublishedFull.of_table (stencil models[8]! 7417) P881 W881 B881
      (by decide +kernel) (by decide +kernel) rfl T881,
    PublishedFull.of_table (stencil models[8]! 8874) P882 W882 B882
      (by decide +kernel) (by decide +kernel) rfl T882,
    PublishedFull.of_table (stencil models[8]! 8875) P883 W883 B883
      (by decide +kernel) (by decide +kernel) rfl T883,
    PublishedFull.of_table (stencil models[8]! 3258) P884 W884 B884
      (by decide +kernel) (by decide +kernel) rfl T884,
    PublishedFull.of_table (stencil models[8]! 9576) P885 W885 B885
      (by decide +kernel) (by decide +kernel) rfl T885,
    PublishedFull.of_table (stencil models[8]! 148) P886 W886 B886
      (by decide +kernel) (by decide +kernel) rfl T886,
    PublishedFull.of_table (stencil models[8]! 2326) P887 W887 B887
      (by decide +kernel) (by decide +kernel) rfl T887,
    PublishedFull.of_table (stencil models[8]! 6700) P888 W888 B888
      (by decide +kernel) (by decide +kernel) rfl T888,
    PublishedFull.of_table (stencil models[8]! 2332) P889 W889 B889
      (by decide +kernel) (by decide +kernel) rfl T889,
    PublishedFull.of_table (stencil models[8]! 6706) P890 W890 B890
      (by decide +kernel) (by decide +kernel) rfl T890,
    PublishedFull.of_table (stencil models[8]! 8884) P891 W891 B891
      (by decide +kernel) (by decide +kernel) rfl T891,
    PublishedFull.of_table (stencil models[8]! 391) P892 W892 B892
      (by decide +kernel) (by decide +kernel) rfl T892,
    PublishedFull.of_table (stencil models[8]! 876) P893 W893 B893
      (by decide +kernel) (by decide +kernel) rfl T893,
    PublishedFull.of_table (stencil models[8]! 877) P894 W894 B894
      (by decide +kernel) (by decide +kernel) rfl T894,
    PublishedFull.of_table (stencil models[8]! 2334) P895 W895 B895
      (by decide +kernel) (by decide +kernel) rfl T895,
    PublishedFull.of_table (stencil models[8]! 2335) P896 W896 B896
      (by decide +kernel) (by decide +kernel) rfl T896,
    PublishedFull.of_table (stencil models[8]! 6708) P897 W897 B897
      (by decide +kernel) (by decide +kernel) rfl T897,
    PublishedFull.of_table (stencil models[8]! 6709) P898 W898 B898
      (by decide +kernel) (by decide +kernel) rfl T898,
    PublishedFull.of_table (stencil models[8]! 1111) P899 W899 B899
      (by decide +kernel) (by decide +kernel) rfl T899,
    PublishedFull.of_table (stencil models[8]! 2569) P900 W900 B900
      (by decide +kernel) (by decide +kernel) rfl T900,
    fun _ absent => by cases absent⟩

end Seven.GateG1.Full8Page1
