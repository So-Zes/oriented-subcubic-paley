module

public import Draft.Core.GatePublishedFull
public import Draft.Parts.Tables.GateG1_48

@[expose] public section

/-! # Published coverage for unrestricted numbered gate rows -/

namespace Seven.GateG1.Full8Page4

open GateSheet GateBits

def codes : List Nat := [9648, 9649, 3349, 7723, 9181, 9666, 9667, 9882, 9883, 1306, 2764, 3484, 7858, 9316, 607, 1308, 2766, 1327, 2785, 7159, 3486, 7860, 9318, 1333, 2791, 7165, 3492, 3493, 7867, 9325, 3511, 7885, 9343, 10044, 10045, 3970, 8344, 1578, 1794, 3738, 8112, 1812, 1813, 3756]

theorem rows : ∀ w ∈ codes, PublishedFull (stencil models[8]! w) := by
  simp only [codes, List.forall_mem_cons]
  exact ⟨
    PublishedFull.of_table (stencil models[8]! 9648) P989 W989 B989
      (by decide +kernel) (by decide +kernel) rfl T989,
    PublishedFull.of_table (stencil models[8]! 9649) P990 W990 B990
      (by decide +kernel) (by decide +kernel) rfl T990,
    PublishedFull.of_table (stencil models[8]! 3349) P991 W991 B991
      (by decide +kernel) (by decide +kernel) rfl T991,
    PublishedFull.of_table (stencil models[8]! 7723) P992 W992 B992
      (by decide +kernel) (by decide +kernel) rfl T992,
    PublishedFull.of_table (stencil models[8]! 9181) P993 W993 B993
      (by decide +kernel) (by decide +kernel) rfl T993,
    PublishedFull.of_table (stencil models[8]! 9666) P994 W994 B994
      (by decide +kernel) (by decide +kernel) rfl T994,
    PublishedFull.of_table (stencil models[8]! 9667) P995 W995 B995
      (by decide +kernel) (by decide +kernel) rfl T995,
    PublishedFull.of_table (stencil models[8]! 9882) P996 W996 B996
      (by decide +kernel) (by decide +kernel) rfl T996,
    PublishedFull.of_table (stencil models[8]! 9883) P997 W997 B997
      (by decide +kernel) (by decide +kernel) rfl T997,
    PublishedFull.of_table (stencil models[8]! 1306) P998 W998 B998
      (by decide +kernel) (by decide +kernel) rfl T998,
    PublishedFull.of_table (stencil models[8]! 2764) P999 W999 B999
      (by decide +kernel) (by decide +kernel) rfl T999,
    PublishedFull.of_table (stencil models[8]! 3484) P1000 W1000 B1000
      (by decide +kernel) (by decide +kernel) rfl T1000,
    PublishedFull.of_table (stencil models[8]! 7858) P1001 W1001 B1001
      (by decide +kernel) (by decide +kernel) rfl T1001,
    PublishedFull.of_table (stencil models[8]! 9316) P1002 W1002 B1002
      (by decide +kernel) (by decide +kernel) rfl T1002,
    PublishedFull.of_table (stencil models[8]! 607) P1003 W1003 B1003
      (by decide +kernel) (by decide +kernel) rfl T1003,
    PublishedFull.of_table (stencil models[8]! 1308) P1004 W1004 B1004
      (by decide +kernel) (by decide +kernel) rfl T1004,
    PublishedFull.of_table (stencil models[8]! 2766) P1005 W1005 B1005
      (by decide +kernel) (by decide +kernel) rfl T1005,
    PublishedFull.of_table (stencil models[8]! 1327) P1006 W1006 B1006
      (by decide +kernel) (by decide +kernel) rfl T1006,
    PublishedFull.of_table (stencil models[8]! 2785) P1007 W1007 B1007
      (by decide +kernel) (by decide +kernel) rfl T1007,
    PublishedFull.of_table (stencil models[8]! 7159) P1008 W1008 B1008
      (by decide +kernel) (by decide +kernel) rfl T1008,
    PublishedFull.of_table (stencil models[8]! 3486) P1009 W1009 B1009
      (by decide +kernel) (by decide +kernel) rfl T1009,
    PublishedFull.of_table (stencil models[8]! 7860) P1010 W1010 B1010
      (by decide +kernel) (by decide +kernel) rfl T1010,
    PublishedFull.of_table (stencil models[8]! 9318) P1011 W1011 B1011
      (by decide +kernel) (by decide +kernel) rfl T1011,
    PublishedFull.of_table (stencil models[8]! 1333) P1012 W1012 B1012
      (by decide +kernel) (by decide +kernel) rfl T1012,
    PublishedFull.of_table (stencil models[8]! 2791) P1013 W1013 B1013
      (by decide +kernel) (by decide +kernel) rfl T1013,
    PublishedFull.of_table (stencil models[8]! 7165) P1014 W1014 B1014
      (by decide +kernel) (by decide +kernel) rfl T1014,
    PublishedFull.of_table (stencil models[8]! 3492) P1015 W1015 B1015
      (by decide +kernel) (by decide +kernel) rfl T1015,
    PublishedFull.of_table (stencil models[8]! 3493) P1016 W1016 B1016
      (by decide +kernel) (by decide +kernel) rfl T1016,
    PublishedFull.of_table (stencil models[8]! 7867) P1017 W1017 B1017
      (by decide +kernel) (by decide +kernel) rfl T1017,
    PublishedFull.of_table (stencil models[8]! 9325) P1018 W1018 B1018
      (by decide +kernel) (by decide +kernel) rfl T1018,
    PublishedFull.of_table (stencil models[8]! 3511) P1019 W1019 B1019
      (by decide +kernel) (by decide +kernel) rfl T1019,
    PublishedFull.of_table (stencil models[8]! 7885) P1020 W1020 B1020
      (by decide +kernel) (by decide +kernel) rfl T1020,
    PublishedFull.of_table (stencil models[8]! 9343) P1021 W1021 B1021
      (by decide +kernel) (by decide +kernel) rfl T1021,
    PublishedFull.of_table (stencil models[8]! 10044) P1022 W1022 B1022
      (by decide +kernel) (by decide +kernel) rfl T1022,
    PublishedFull.of_table (stencil models[8]! 10045) P1023 W1023 B1023
      (by decide +kernel) (by decide +kernel) rfl T1023,
    PublishedFull.of_table (stencil models[8]! 3970) P1024 W1024 B1024
      (by decide +kernel) (by decide +kernel) rfl T1024,
    PublishedFull.of_table (stencil models[8]! 8344) P1025 W1025 B1025
      (by decide +kernel) (by decide +kernel) rfl T1025,
    PublishedFull.of_table (stencil models[8]! 1578) P1026 W1026 B1026
      (by decide +kernel) (by decide +kernel) rfl T1026,
    PublishedFull.of_table (stencil models[8]! 1794) P1027 W1027 B1027
      (by decide +kernel) (by decide +kernel) rfl T1027,
    PublishedFull.of_table (stencil models[8]! 3738) P1028 W1028 B1028
      (by decide +kernel) (by decide +kernel) rfl T1028,
    PublishedFull.of_table (stencil models[8]! 8112) P1029 W1029 B1029
      (by decide +kernel) (by decide +kernel) rfl T1029,
    PublishedFull.of_table (stencil models[8]! 1812) P1030 W1030 B1030
      (by decide +kernel) (by decide +kernel) rfl T1030,
    PublishedFull.of_table (stencil models[8]! 1813) P1031 W1031 B1031
      (by decide +kernel) (by decide +kernel) rfl T1031,
    PublishedFull.of_table (stencil models[8]! 3756) P1032 W1032 B1032
      (by decide +kernel) (by decide +kernel) rfl T1032,
    fun _ absent => by cases absent⟩

end Seven.GateG1.Full8Page4
