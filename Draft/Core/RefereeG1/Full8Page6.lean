module

public import Draft.Core.GatePublishedFull
public import Draft.Parts.Tables.GateG1_49

@[expose] public section

/-! # Published coverage for unrestricted numbered gate rows -/

namespace Seven.GateG1.Full8Page6

open GateSheet GateBits

def codes : List Nat := [13240, 13474, 13960, 15418, 14176, 15634, 13242, 13944, 15402, 13476, 13477, 13962, 15420, 15421, 14178, 15636, 13483, 13968, 13969, 15426, 15427, 15643, 14202, 14203, 15660, 15661, 16147, 16363, 6752, 6968, 8912, 437, 2381, 6755, 443, 929, 2387, 6761, 2603, 6977, 2621, 6995, 3107, 7481]

theorem rows : ∀ w ∈ codes, PublishedFull (stencil models[8]! w) := by
  simp only [codes, List.forall_mem_cons]
  exact ⟨
    PublishedFull.of_table (stencil models[8]! 13240) P1077 W1077 B1077
      (by decide +kernel) (by decide +kernel) rfl T1077,
    PublishedFull.of_table (stencil models[8]! 13474) P1078 W1078 B1078
      (by decide +kernel) (by decide +kernel) rfl T1078,
    PublishedFull.of_table (stencil models[8]! 13960) P1079 W1079 B1079
      (by decide +kernel) (by decide +kernel) rfl T1079,
    PublishedFull.of_table (stencil models[8]! 15418) P1080 W1080 B1080
      (by decide +kernel) (by decide +kernel) rfl T1080,
    PublishedFull.of_table (stencil models[8]! 14176) P1081 W1081 B1081
      (by decide +kernel) (by decide +kernel) rfl T1081,
    PublishedFull.of_table (stencil models[8]! 15634) P1082 W1082 B1082
      (by decide +kernel) (by decide +kernel) rfl T1082,
    PublishedFull.of_table (stencil models[8]! 13242) P1083 W1083 B1083
      (by decide +kernel) (by decide +kernel) rfl T1083,
    PublishedFull.of_table (stencil models[8]! 13944) P1084 W1084 B1084
      (by decide +kernel) (by decide +kernel) rfl T1084,
    PublishedFull.of_table (stencil models[8]! 15402) P1085 W1085 B1085
      (by decide +kernel) (by decide +kernel) rfl T1085,
    PublishedFull.of_table (stencil models[8]! 13476) P1086 W1086 B1086
      (by decide +kernel) (by decide +kernel) rfl T1086,
    PublishedFull.of_table (stencil models[8]! 13477) P1087 W1087 B1087
      (by decide +kernel) (by decide +kernel) rfl T1087,
    PublishedFull.of_table (stencil models[8]! 13962) P1088 W1088 B1088
      (by decide +kernel) (by decide +kernel) rfl T1088,
    PublishedFull.of_table (stencil models[8]! 15420) P1089 W1089 B1089
      (by decide +kernel) (by decide +kernel) rfl T1089,
    PublishedFull.of_table (stencil models[8]! 15421) P1090 W1090 B1090
      (by decide +kernel) (by decide +kernel) rfl T1090,
    PublishedFull.of_table (stencil models[8]! 14178) P1091 W1091 B1091
      (by decide +kernel) (by decide +kernel) rfl T1091,
    PublishedFull.of_table (stencil models[8]! 15636) P1092 W1092 B1092
      (by decide +kernel) (by decide +kernel) rfl T1092,
    PublishedFull.of_table (stencil models[8]! 13483) P1093 W1093 B1093
      (by decide +kernel) (by decide +kernel) rfl T1093,
    PublishedFull.of_table (stencil models[8]! 13968) P1094 W1094 B1094
      (by decide +kernel) (by decide +kernel) rfl T1094,
    PublishedFull.of_table (stencil models[8]! 13969) P1095 W1095 B1095
      (by decide +kernel) (by decide +kernel) rfl T1095,
    PublishedFull.of_table (stencil models[8]! 15426) P1096 W1096 B1096
      (by decide +kernel) (by decide +kernel) rfl T1096,
    PublishedFull.of_table (stencil models[8]! 15427) P1097 W1097 B1097
      (by decide +kernel) (by decide +kernel) rfl T1097,
    PublishedFull.of_table (stencil models[8]! 15643) P1098 W1098 B1098
      (by decide +kernel) (by decide +kernel) rfl T1098,
    PublishedFull.of_table (stencil models[8]! 14202) P1099 W1099 B1099
      (by decide +kernel) (by decide +kernel) rfl T1099,
    PublishedFull.of_table (stencil models[8]! 14203) P1100 W1100 B1100
      (by decide +kernel) (by decide +kernel) rfl T1100,
    PublishedFull.of_table (stencil models[8]! 15660) P1101 W1101 B1101
      (by decide +kernel) (by decide +kernel) rfl T1101,
    PublishedFull.of_table (stencil models[8]! 15661) P1102 W1102 B1102
      (by decide +kernel) (by decide +kernel) rfl T1102,
    PublishedFull.of_table (stencil models[8]! 16147) P1103 W1103 B1103
      (by decide +kernel) (by decide +kernel) rfl T1103,
    PublishedFull.of_table (stencil models[8]! 16363) P1104 W1104 B1104
      (by decide +kernel) (by decide +kernel) rfl T1104,
    PublishedFull.of_table (stencil models[8]! 6752) P1105 W1105 B1105
      (by decide +kernel) (by decide +kernel) rfl T1105,
    PublishedFull.of_table (stencil models[8]! 6968) P1106 W1106 B1106
      (by decide +kernel) (by decide +kernel) rfl T1106,
    PublishedFull.of_table (stencil models[8]! 8912) P1107 W1107 B1107
      (by decide +kernel) (by decide +kernel) rfl T1107,
    PublishedFull.of_table (stencil models[8]! 437) P1108 W1108 B1108
      (by decide +kernel) (by decide +kernel) rfl T1108,
    PublishedFull.of_table (stencil models[8]! 2381) P1109 W1109 B1109
      (by decide +kernel) (by decide +kernel) rfl T1109,
    PublishedFull.of_table (stencil models[8]! 6755) P1110 W1110 B1110
      (by decide +kernel) (by decide +kernel) rfl T1110,
    PublishedFull.of_table (stencil models[8]! 443) P1111 W1111 B1111
      (by decide +kernel) (by decide +kernel) rfl T1111,
    PublishedFull.of_table (stencil models[8]! 929) P1112 W1112 B1112
      (by decide +kernel) (by decide +kernel) rfl T1112,
    PublishedFull.of_table (stencil models[8]! 2387) P1113 W1113 B1113
      (by decide +kernel) (by decide +kernel) rfl T1113,
    PublishedFull.of_table (stencil models[8]! 6761) P1114 W1114 B1114
      (by decide +kernel) (by decide +kernel) rfl T1114,
    PublishedFull.of_table (stencil models[8]! 2603) P1115 W1115 B1115
      (by decide +kernel) (by decide +kernel) rfl T1115,
    PublishedFull.of_table (stencil models[8]! 6977) P1116 W1116 B1116
      (by decide +kernel) (by decide +kernel) rfl T1116,
    PublishedFull.of_table (stencil models[8]! 2621) P1117 W1117 B1117
      (by decide +kernel) (by decide +kernel) rfl T1117,
    PublishedFull.of_table (stencil models[8]! 6995) P1118 W1118 B1118
      (by decide +kernel) (by decide +kernel) rfl T1118,
    PublishedFull.of_table (stencil models[8]! 3107) P1119 W1119 B1119
      (by decide +kernel) (by decide +kernel) rfl T1119,
    PublishedFull.of_table (stencil models[8]! 7481) P1120 W1120 B1120
      (by decide +kernel) (by decide +kernel) rfl T1120,
    fun _ absent => by cases absent⟩

end Seven.GateG1.Full8Page6
