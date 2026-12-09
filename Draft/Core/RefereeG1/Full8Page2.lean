module

public import Draft.Core.GatePublishedFull
public import Draft.Parts.Tables.GateG1_46
public import Draft.Parts.Tables.GateG1_47

@[expose] public section

/-! # Published coverage for unrestricted numbered gate rows -/

namespace Seven.GateG1.Full8Page2

open GateSheet GateBits

def codes : List Nat := [6943, 3054, 3055, 7428, 7429, 8886, 8887, 1117, 2575, 6949, 3060, 3061, 7434, 7435, 8892, 8893, 3295, 7669, 9127, 9612, 9613, 202, 418, 904, 6736, 922, 6754, 1138, 6970, 7456, 928, 2386, 6760, 1144, 2602, 6976, 3088, 7462, 8920, 3106, 7480, 8938, 3322, 7696]

theorem rows : ∀ w ∈ codes, PublishedFull (stencil models[8]! w) := by
  simp only [codes, List.forall_mem_cons]
  exact ⟨
    PublishedFull.of_table (stencil models[8]! 6943) P901 W901 B901
      (by decide +kernel) (by decide +kernel) rfl T901,
    PublishedFull.of_table (stencil models[8]! 3054) P902 W902 B902
      (by decide +kernel) (by decide +kernel) rfl T902,
    PublishedFull.of_table (stencil models[8]! 3055) P903 W903 B903
      (by decide +kernel) (by decide +kernel) rfl T903,
    PublishedFull.of_table (stencil models[8]! 7428) P904 W904 B904
      (by decide +kernel) (by decide +kernel) rfl T904,
    PublishedFull.of_table (stencil models[8]! 7429) P905 W905 B905
      (by decide +kernel) (by decide +kernel) rfl T905,
    PublishedFull.of_table (stencil models[8]! 8886) P906 W906 B906
      (by decide +kernel) (by decide +kernel) rfl T906,
    PublishedFull.of_table (stencil models[8]! 8887) P907 W907 B907
      (by decide +kernel) (by decide +kernel) rfl T907,
    PublishedFull.of_table (stencil models[8]! 1117) P908 W908 B908
      (by decide +kernel) (by decide +kernel) rfl T908,
    PublishedFull.of_table (stencil models[8]! 2575) P909 W909 B909
      (by decide +kernel) (by decide +kernel) rfl T909,
    PublishedFull.of_table (stencil models[8]! 6949) P910 W910 B910
      (by decide +kernel) (by decide +kernel) rfl T910,
    PublishedFull.of_table (stencil models[8]! 3060) P911 W911 B911
      (by decide +kernel) (by decide +kernel) rfl T911,
    PublishedFull.of_table (stencil models[8]! 3061) P912 W912 B912
      (by decide +kernel) (by decide +kernel) rfl T912,
    PublishedFull.of_table (stencil models[8]! 7434) P913 W913 B913
      (by decide +kernel) (by decide +kernel) rfl T913,
    PublishedFull.of_table (stencil models[8]! 7435) P914 W914 B914
      (by decide +kernel) (by decide +kernel) rfl T914,
    PublishedFull.of_table (stencil models[8]! 8892) P915 W915 B915
      (by decide +kernel) (by decide +kernel) rfl T915,
    PublishedFull.of_table (stencil models[8]! 8893) P916 W916 B916
      (by decide +kernel) (by decide +kernel) rfl T916,
    PublishedFull.of_table (stencil models[8]! 3295) P917 W917 B917
      (by decide +kernel) (by decide +kernel) rfl T917,
    PublishedFull.of_table (stencil models[8]! 7669) P918 W918 B918
      (by decide +kernel) (by decide +kernel) rfl T918,
    PublishedFull.of_table (stencil models[8]! 9127) P919 W919 B919
      (by decide +kernel) (by decide +kernel) rfl T919,
    PublishedFull.of_table (stencil models[8]! 9612) P920 W920 B920
      (by decide +kernel) (by decide +kernel) rfl T920,
    PublishedFull.of_table (stencil models[8]! 9613) P921 W921 B921
      (by decide +kernel) (by decide +kernel) rfl T921,
    PublishedFull.of_table (stencil models[8]! 202) P922 W922 B922
      (by decide +kernel) (by decide +kernel) rfl T922,
    PublishedFull.of_table (stencil models[8]! 418) P923 W923 B923
      (by decide +kernel) (by decide +kernel) rfl T923,
    PublishedFull.of_table (stencil models[8]! 904) P924 W924 B924
      (by decide +kernel) (by decide +kernel) rfl T924,
    PublishedFull.of_table (stencil models[8]! 6736) P925 W925 B925
      (by decide +kernel) (by decide +kernel) rfl T925,
    PublishedFull.of_table (stencil models[8]! 922) P926 W926 B926
      (by decide +kernel) (by decide +kernel) rfl T926,
    PublishedFull.of_table (stencil models[8]! 6754) P927 W927 B927
      (by decide +kernel) (by decide +kernel) rfl T927,
    PublishedFull.of_table (stencil models[8]! 1138) P928 W928 B928
      (by decide +kernel) (by decide +kernel) rfl T928,
    PublishedFull.of_table (stencil models[8]! 6970) P929 W929 B929
      (by decide +kernel) (by decide +kernel) rfl T929,
    PublishedFull.of_table (stencil models[8]! 7456) P930 W930 B930
      (by decide +kernel) (by decide +kernel) rfl T930,
    PublishedFull.of_table (stencil models[8]! 928) P931 W931 B931
      (by decide +kernel) (by decide +kernel) rfl T931,
    PublishedFull.of_table (stencil models[8]! 2386) P932 W932 B932
      (by decide +kernel) (by decide +kernel) rfl T932,
    PublishedFull.of_table (stencil models[8]! 6760) P933 W933 B933
      (by decide +kernel) (by decide +kernel) rfl T933,
    PublishedFull.of_table (stencil models[8]! 1144) P934 W934 B934
      (by decide +kernel) (by decide +kernel) rfl T934,
    PublishedFull.of_table (stencil models[8]! 2602) P935 W935 B935
      (by decide +kernel) (by decide +kernel) rfl T935,
    PublishedFull.of_table (stencil models[8]! 6976) P936 W936 B936
      (by decide +kernel) (by decide +kernel) rfl T936,
    PublishedFull.of_table (stencil models[8]! 3088) P937 W937 B937
      (by decide +kernel) (by decide +kernel) rfl T937,
    PublishedFull.of_table (stencil models[8]! 7462) P938 W938 B938
      (by decide +kernel) (by decide +kernel) rfl T938,
    PublishedFull.of_table (stencil models[8]! 8920) P939 W939 B939
      (by decide +kernel) (by decide +kernel) rfl T939,
    PublishedFull.of_table (stencil models[8]! 3106) P940 W940 B940
      (by decide +kernel) (by decide +kernel) rfl T940,
    PublishedFull.of_table (stencil models[8]! 7480) P941 W941 B941
      (by decide +kernel) (by decide +kernel) rfl T941,
    PublishedFull.of_table (stencil models[8]! 8938) P942 W942 B942
      (by decide +kernel) (by decide +kernel) rfl T942,
    PublishedFull.of_table (stencil models[8]! 3322) P943 W943 B943
      (by decide +kernel) (by decide +kernel) rfl T943,
    PublishedFull.of_table (stencil models[8]! 7696) P944 W944 B944
      (by decide +kernel) (by decide +kernel) rfl T944,
    fun _ absent => by cases absent⟩

end Seven.GateG1.Full8Page2
