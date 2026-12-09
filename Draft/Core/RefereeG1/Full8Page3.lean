module

public import Draft.Core.GatePublishedFull
public import Draft.Parts.Tables.GateG1_47
public import Draft.Parts.Tables.GateG1_48

@[expose] public section

/-! # Published coverage for unrestricted numbered gate rows -/

namespace Seven.GateG1.Full8Page3

open GateSheet GateBits

def codes : List Nat := [9154, 9640, 445, 930, 931, 2389, 6762, 6763, 1146, 1147, 2605, 6978, 6979, 3091, 7464, 7465, 8923, 1165, 2623, 6997, 3109, 7482, 7483, 8941, 3325, 7698, 7699, 9157, 9643, 1171, 2629, 7003, 3114, 3115, 7488, 7489, 8946, 8947, 3330, 3331, 7704, 7705, 9162, 9163]

theorem rows : ∀ w ∈ codes, PublishedFull (stencil models[8]! w) := by
  simp only [codes, List.forall_mem_cons]
  exact ⟨
    PublishedFull.of_table (stencil models[8]! 9154) P945 W945 B945
      (by decide +kernel) (by decide +kernel) rfl T945,
    PublishedFull.of_table (stencil models[8]! 9640) P946 W946 B946
      (by decide +kernel) (by decide +kernel) rfl T946,
    PublishedFull.of_table (stencil models[8]! 445) P947 W947 B947
      (by decide +kernel) (by decide +kernel) rfl T947,
    PublishedFull.of_table (stencil models[8]! 930) P948 W948 B948
      (by decide +kernel) (by decide +kernel) rfl T948,
    PublishedFull.of_table (stencil models[8]! 931) P949 W949 B949
      (by decide +kernel) (by decide +kernel) rfl T949,
    PublishedFull.of_table (stencil models[8]! 2389) P950 W950 B950
      (by decide +kernel) (by decide +kernel) rfl T950,
    PublishedFull.of_table (stencil models[8]! 6762) P951 W951 B951
      (by decide +kernel) (by decide +kernel) rfl T951,
    PublishedFull.of_table (stencil models[8]! 6763) P952 W952 B952
      (by decide +kernel) (by decide +kernel) rfl T952,
    PublishedFull.of_table (stencil models[8]! 1146) P953 W953 B953
      (by decide +kernel) (by decide +kernel) rfl T953,
    PublishedFull.of_table (stencil models[8]! 1147) P954 W954 B954
      (by decide +kernel) (by decide +kernel) rfl T954,
    PublishedFull.of_table (stencil models[8]! 2605) P955 W955 B955
      (by decide +kernel) (by decide +kernel) rfl T955,
    PublishedFull.of_table (stencil models[8]! 6978) P956 W956 B956
      (by decide +kernel) (by decide +kernel) rfl T956,
    PublishedFull.of_table (stencil models[8]! 6979) P957 W957 B957
      (by decide +kernel) (by decide +kernel) rfl T957,
    PublishedFull.of_table (stencil models[8]! 3091) P958 W958 B958
      (by decide +kernel) (by decide +kernel) rfl T958,
    PublishedFull.of_table (stencil models[8]! 7464) P959 W959 B959
      (by decide +kernel) (by decide +kernel) rfl T959,
    PublishedFull.of_table (stencil models[8]! 7465) P960 W960 B960
      (by decide +kernel) (by decide +kernel) rfl T960,
    PublishedFull.of_table (stencil models[8]! 8923) P961 W961 B961
      (by decide +kernel) (by decide +kernel) rfl T961,
    PublishedFull.of_table (stencil models[8]! 1165) P962 W962 B962
      (by decide +kernel) (by decide +kernel) rfl T962,
    PublishedFull.of_table (stencil models[8]! 2623) P963 W963 B963
      (by decide +kernel) (by decide +kernel) rfl T963,
    PublishedFull.of_table (stencil models[8]! 6997) P964 W964 B964
      (by decide +kernel) (by decide +kernel) rfl T964,
    PublishedFull.of_table (stencil models[8]! 3109) P965 W965 B965
      (by decide +kernel) (by decide +kernel) rfl T965,
    PublishedFull.of_table (stencil models[8]! 7482) P966 W966 B966
      (by decide +kernel) (by decide +kernel) rfl T966,
    PublishedFull.of_table (stencil models[8]! 7483) P967 W967 B967
      (by decide +kernel) (by decide +kernel) rfl T967,
    PublishedFull.of_table (stencil models[8]! 8941) P968 W968 B968
      (by decide +kernel) (by decide +kernel) rfl T968,
    PublishedFull.of_table (stencil models[8]! 3325) P969 W969 B969
      (by decide +kernel) (by decide +kernel) rfl T969,
    PublishedFull.of_table (stencil models[8]! 7698) P970 W970 B970
      (by decide +kernel) (by decide +kernel) rfl T970,
    PublishedFull.of_table (stencil models[8]! 7699) P971 W971 B971
      (by decide +kernel) (by decide +kernel) rfl T971,
    PublishedFull.of_table (stencil models[8]! 9157) P972 W972 B972
      (by decide +kernel) (by decide +kernel) rfl T972,
    PublishedFull.of_table (stencil models[8]! 9643) P973 W973 B973
      (by decide +kernel) (by decide +kernel) rfl T973,
    PublishedFull.of_table (stencil models[8]! 1171) P974 W974 B974
      (by decide +kernel) (by decide +kernel) rfl T974,
    PublishedFull.of_table (stencil models[8]! 2629) P975 W975 B975
      (by decide +kernel) (by decide +kernel) rfl T975,
    PublishedFull.of_table (stencil models[8]! 7003) P976 W976 B976
      (by decide +kernel) (by decide +kernel) rfl T976,
    PublishedFull.of_table (stencil models[8]! 3114) P977 W977 B977
      (by decide +kernel) (by decide +kernel) rfl T977,
    PublishedFull.of_table (stencil models[8]! 3115) P978 W978 B978
      (by decide +kernel) (by decide +kernel) rfl T978,
    PublishedFull.of_table (stencil models[8]! 7488) P979 W979 B979
      (by decide +kernel) (by decide +kernel) rfl T979,
    PublishedFull.of_table (stencil models[8]! 7489) P980 W980 B980
      (by decide +kernel) (by decide +kernel) rfl T980,
    PublishedFull.of_table (stencil models[8]! 8946) P981 W981 B981
      (by decide +kernel) (by decide +kernel) rfl T981,
    PublishedFull.of_table (stencil models[8]! 8947) P982 W982 B982
      (by decide +kernel) (by decide +kernel) rfl T982,
    PublishedFull.of_table (stencil models[8]! 3330) P983 W983 B983
      (by decide +kernel) (by decide +kernel) rfl T983,
    PublishedFull.of_table (stencil models[8]! 3331) P984 W984 B984
      (by decide +kernel) (by decide +kernel) rfl T984,
    PublishedFull.of_table (stencil models[8]! 7704) P985 W985 B985
      (by decide +kernel) (by decide +kernel) rfl T985,
    PublishedFull.of_table (stencil models[8]! 7705) P986 W986 B986
      (by decide +kernel) (by decide +kernel) rfl T986,
    PublishedFull.of_table (stencil models[8]! 9162) P987 W987 B987
      (by decide +kernel) (by decide +kernel) rfl T987,
    PublishedFull.of_table (stencil models[8]! 9163) P988 W988 B988
      (by decide +kernel) (by decide +kernel) rfl T988,
    fun _ absent => by cases absent⟩

end Seven.GateG1.Full8Page3
