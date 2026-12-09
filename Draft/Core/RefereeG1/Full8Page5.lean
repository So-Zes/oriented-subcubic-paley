module

public import Draft.Core.GatePublishedFull
public import Draft.Parts.Tables.GateG1_48
public import Draft.Parts.Tables.GateG1_49

@[expose] public section

/-! # Published coverage for unrestricted numbered gate rows -/

namespace Seven.GateG1.Full8Page5

open GateSheet GateBits

def codes : List Nat := [8130, 3972, 8346, 1818, 1819, 3762, 3763, 8136, 8137, 3978, 8352, 3996, 3997, 8370, 8371, 10315, 10531, 4492, 4708, 4726, 5212, 11044, 5428, 11260, 4729, 5215, 11047, 4734, 4735, 5220, 5221, 11052, 11053, 5436, 5437, 11268, 11269, 5454, 5455, 11286, 11287, 11773, 11989, 13234]

theorem rows : ∀ w ∈ codes, PublishedFull (stencil models[8]! w) := by
  simp only [codes, List.forall_mem_cons]
  exact ⟨
    PublishedFull.of_table (stencil models[8]! 8130) P1033 W1033 B1033
      (by decide +kernel) (by decide +kernel) rfl T1033,
    PublishedFull.of_table (stencil models[8]! 3972) P1034 W1034 B1034
      (by decide +kernel) (by decide +kernel) rfl T1034,
    PublishedFull.of_table (stencil models[8]! 8346) P1035 W1035 B1035
      (by decide +kernel) (by decide +kernel) rfl T1035,
    PublishedFull.of_table (stencil models[8]! 1818) P1036 W1036 B1036
      (by decide +kernel) (by decide +kernel) rfl T1036,
    PublishedFull.of_table (stencil models[8]! 1819) P1037 W1037 B1037
      (by decide +kernel) (by decide +kernel) rfl T1037,
    PublishedFull.of_table (stencil models[8]! 3762) P1038 W1038 B1038
      (by decide +kernel) (by decide +kernel) rfl T1038,
    PublishedFull.of_table (stencil models[8]! 3763) P1039 W1039 B1039
      (by decide +kernel) (by decide +kernel) rfl T1039,
    PublishedFull.of_table (stencil models[8]! 8136) P1040 W1040 B1040
      (by decide +kernel) (by decide +kernel) rfl T1040,
    PublishedFull.of_table (stencil models[8]! 8137) P1041 W1041 B1041
      (by decide +kernel) (by decide +kernel) rfl T1041,
    PublishedFull.of_table (stencil models[8]! 3978) P1042 W1042 B1042
      (by decide +kernel) (by decide +kernel) rfl T1042,
    PublishedFull.of_table (stencil models[8]! 8352) P1043 W1043 B1043
      (by decide +kernel) (by decide +kernel) rfl T1043,
    PublishedFull.of_table (stencil models[8]! 3996) P1044 W1044 B1044
      (by decide +kernel) (by decide +kernel) rfl T1044,
    PublishedFull.of_table (stencil models[8]! 3997) P1045 W1045 B1045
      (by decide +kernel) (by decide +kernel) rfl T1045,
    PublishedFull.of_table (stencil models[8]! 8370) P1046 W1046 B1046
      (by decide +kernel) (by decide +kernel) rfl T1046,
    PublishedFull.of_table (stencil models[8]! 8371) P1047 W1047 B1047
      (by decide +kernel) (by decide +kernel) rfl T1047,
    PublishedFull.of_table (stencil models[8]! 10315) P1048 W1048 B1048
      (by decide +kernel) (by decide +kernel) rfl T1048,
    PublishedFull.of_table (stencil models[8]! 10531) P1049 W1049 B1049
      (by decide +kernel) (by decide +kernel) rfl T1049,
    PublishedFull.of_table (stencil models[8]! 4492) P1050 W1050 B1050
      (by decide +kernel) (by decide +kernel) rfl T1050,
    PublishedFull.of_table (stencil models[8]! 4708) P1051 W1051 B1051
      (by decide +kernel) (by decide +kernel) rfl T1051,
    PublishedFull.of_table (stencil models[8]! 4726) P1052 W1052 B1052
      (by decide +kernel) (by decide +kernel) rfl T1052,
    PublishedFull.of_table (stencil models[8]! 5212) P1053 W1053 B1053
      (by decide +kernel) (by decide +kernel) rfl T1053,
    PublishedFull.of_table (stencil models[8]! 11044) P1054 W1054 B1054
      (by decide +kernel) (by decide +kernel) rfl T1054,
    PublishedFull.of_table (stencil models[8]! 5428) P1055 W1055 B1055
      (by decide +kernel) (by decide +kernel) rfl T1055,
    PublishedFull.of_table (stencil models[8]! 11260) P1056 W1056 B1056
      (by decide +kernel) (by decide +kernel) rfl T1056,
    PublishedFull.of_table (stencil models[8]! 4729) P1057 W1057 B1057
      (by decide +kernel) (by decide +kernel) rfl T1057,
    PublishedFull.of_table (stencil models[8]! 5215) P1058 W1058 B1058
      (by decide +kernel) (by decide +kernel) rfl T1058,
    PublishedFull.of_table (stencil models[8]! 11047) P1059 W1059 B1059
      (by decide +kernel) (by decide +kernel) rfl T1059,
    PublishedFull.of_table (stencil models[8]! 4734) P1060 W1060 B1060
      (by decide +kernel) (by decide +kernel) rfl T1060,
    PublishedFull.of_table (stencil models[8]! 4735) P1061 W1061 B1061
      (by decide +kernel) (by decide +kernel) rfl T1061,
    PublishedFull.of_table (stencil models[8]! 5220) P1062 W1062 B1062
      (by decide +kernel) (by decide +kernel) rfl T1062,
    PublishedFull.of_table (stencil models[8]! 5221) P1063 W1063 B1063
      (by decide +kernel) (by decide +kernel) rfl T1063,
    PublishedFull.of_table (stencil models[8]! 11052) P1064 W1064 B1064
      (by decide +kernel) (by decide +kernel) rfl T1064,
    PublishedFull.of_table (stencil models[8]! 11053) P1065 W1065 B1065
      (by decide +kernel) (by decide +kernel) rfl T1065,
    PublishedFull.of_table (stencil models[8]! 5436) P1066 W1066 B1066
      (by decide +kernel) (by decide +kernel) rfl T1066,
    PublishedFull.of_table (stencil models[8]! 5437) P1067 W1067 B1067
      (by decide +kernel) (by decide +kernel) rfl T1067,
    PublishedFull.of_table (stencil models[8]! 11268) P1068 W1068 B1068
      (by decide +kernel) (by decide +kernel) rfl T1068,
    PublishedFull.of_table (stencil models[8]! 11269) P1069 W1069 B1069
      (by decide +kernel) (by decide +kernel) rfl T1069,
    PublishedFull.of_table (stencil models[8]! 5454) P1070 W1070 B1070
      (by decide +kernel) (by decide +kernel) rfl T1070,
    PublishedFull.of_table (stencil models[8]! 5455) P1071 W1071 B1071
      (by decide +kernel) (by decide +kernel) rfl T1071,
    PublishedFull.of_table (stencil models[8]! 11286) P1072 W1072 B1072
      (by decide +kernel) (by decide +kernel) rfl T1072,
    PublishedFull.of_table (stencil models[8]! 11287) P1073 W1073 B1073
      (by decide +kernel) (by decide +kernel) rfl T1073,
    PublishedFull.of_table (stencil models[8]! 11773) P1074 W1074 B1074
      (by decide +kernel) (by decide +kernel) rfl T1074,
    PublishedFull.of_table (stencil models[8]! 11989) P1075 W1075 B1075
      (by decide +kernel) (by decide +kernel) rfl T1075,
    PublishedFull.of_table (stencil models[8]! 13234) P1076 W1076 B1076
      (by decide +kernel) (by decide +kernel) rfl T1076,
    fun _ absent => by cases absent⟩

end Seven.GateG1.Full8Page5
