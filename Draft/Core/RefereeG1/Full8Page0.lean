module

public import Draft.Core.GatePublishedFull
public import Draft.Parts.Tables.GateG1_45
public import Draft.Parts.Tables.GateG1_46

@[expose] public section

/-! # Published coverage for unrestricted numbered gate rows -/

namespace Seven.GateG1.Full8Page0

open GateSheet GateBits

def codes : List Nat := [6673, 2305, 6679, 2521, 8857, 3241, 7615, 9073, 364, 849, 6681, 1065, 7383, 1084, 2542, 6916, 3028, 7401, 8860, 7617, 1090, 2548, 6922, 3033, 3034, 7407, 7408, 8865, 8866, 3249, 3250, 9082, 3268, 7642, 9100, 9586, 9802, 366, 852, 6684, 1068, 6900, 7386, 1086]

theorem rows : ∀ w ∈ codes, PublishedFull (stencil models[8]! w) := by
  simp only [codes, List.forall_mem_cons]
  exact ⟨
    PublishedFull.of_table (stencil models[8]! 6673) P813 W813 B813
      (by decide +kernel) (by decide +kernel) rfl T813,
    PublishedFull.of_table (stencil models[8]! 2305) P814 W814 B814
      (by decide +kernel) (by decide +kernel) rfl T814,
    PublishedFull.of_table (stencil models[8]! 6679) P815 W815 B815
      (by decide +kernel) (by decide +kernel) rfl T815,
    PublishedFull.of_table (stencil models[8]! 2521) P816 W816 B816
      (by decide +kernel) (by decide +kernel) rfl T816,
    PublishedFull.of_table (stencil models[8]! 8857) P817 W817 B817
      (by decide +kernel) (by decide +kernel) rfl T817,
    PublishedFull.of_table (stencil models[8]! 3241) P818 W818 B818
      (by decide +kernel) (by decide +kernel) rfl T818,
    PublishedFull.of_table (stencil models[8]! 7615) P819 W819 B819
      (by decide +kernel) (by decide +kernel) rfl T819,
    PublishedFull.of_table (stencil models[8]! 9073) P820 W820 B820
      (by decide +kernel) (by decide +kernel) rfl T820,
    PublishedFull.of_table (stencil models[8]! 364) P821 W821 B821
      (by decide +kernel) (by decide +kernel) rfl T821,
    PublishedFull.of_table (stencil models[8]! 849) P822 W822 B822
      (by decide +kernel) (by decide +kernel) rfl T822,
    PublishedFull.of_table (stencil models[8]! 6681) P823 W823 B823
      (by decide +kernel) (by decide +kernel) rfl T823,
    PublishedFull.of_table (stencil models[8]! 1065) P824 W824 B824
      (by decide +kernel) (by decide +kernel) rfl T824,
    PublishedFull.of_table (stencil models[8]! 7383) P825 W825 B825
      (by decide +kernel) (by decide +kernel) rfl T825,
    PublishedFull.of_table (stencil models[8]! 1084) P826 W826 B826
      (by decide +kernel) (by decide +kernel) rfl T826,
    PublishedFull.of_table (stencil models[8]! 2542) P827 W827 B827
      (by decide +kernel) (by decide +kernel) rfl T827,
    PublishedFull.of_table (stencil models[8]! 6916) P828 W828 B828
      (by decide +kernel) (by decide +kernel) rfl T828,
    PublishedFull.of_table (stencil models[8]! 3028) P829 W829 B829
      (by decide +kernel) (by decide +kernel) rfl T829,
    PublishedFull.of_table (stencil models[8]! 7401) P830 W830 B830
      (by decide +kernel) (by decide +kernel) rfl T830,
    PublishedFull.of_table (stencil models[8]! 8860) P831 W831 B831
      (by decide +kernel) (by decide +kernel) rfl T831,
    PublishedFull.of_table (stencil models[8]! 7617) P832 W832 B832
      (by decide +kernel) (by decide +kernel) rfl T832,
    PublishedFull.of_table (stencil models[8]! 1090) P833 W833 B833
      (by decide +kernel) (by decide +kernel) rfl T833,
    PublishedFull.of_table (stencil models[8]! 2548) P834 W834 B834
      (by decide +kernel) (by decide +kernel) rfl T834,
    PublishedFull.of_table (stencil models[8]! 6922) P835 W835 B835
      (by decide +kernel) (by decide +kernel) rfl T835,
    PublishedFull.of_table (stencil models[8]! 3033) P836 W836 B836
      (by decide +kernel) (by decide +kernel) rfl T836,
    PublishedFull.of_table (stencil models[8]! 3034) P837 W837 B837
      (by decide +kernel) (by decide +kernel) rfl T837,
    PublishedFull.of_table (stencil models[8]! 7407) P838 W838 B838
      (by decide +kernel) (by decide +kernel) rfl T838,
    PublishedFull.of_table (stencil models[8]! 7408) P839 W839 B839
      (by decide +kernel) (by decide +kernel) rfl T839,
    PublishedFull.of_table (stencil models[8]! 8865) P840 W840 B840
      (by decide +kernel) (by decide +kernel) rfl T840,
    PublishedFull.of_table (stencil models[8]! 8866) P841 W841 B841
      (by decide +kernel) (by decide +kernel) rfl T841,
    PublishedFull.of_table (stencil models[8]! 3249) P842 W842 B842
      (by decide +kernel) (by decide +kernel) rfl T842,
    PublishedFull.of_table (stencil models[8]! 3250) P843 W843 B843
      (by decide +kernel) (by decide +kernel) rfl T843,
    PublishedFull.of_table (stencil models[8]! 9082) P844 W844 B844
      (by decide +kernel) (by decide +kernel) rfl T844,
    PublishedFull.of_table (stencil models[8]! 3268) P845 W845 B845
      (by decide +kernel) (by decide +kernel) rfl T845,
    PublishedFull.of_table (stencil models[8]! 7642) P846 W846 B846
      (by decide +kernel) (by decide +kernel) rfl T846,
    PublishedFull.of_table (stencil models[8]! 9100) P847 W847 B847
      (by decide +kernel) (by decide +kernel) rfl T847,
    PublishedFull.of_table (stencil models[8]! 9586) P848 W848 B848
      (by decide +kernel) (by decide +kernel) rfl T848,
    PublishedFull.of_table (stencil models[8]! 9802) P849 W849 B849
      (by decide +kernel) (by decide +kernel) rfl T849,
    PublishedFull.of_table (stencil models[8]! 366) P850 W850 B850
      (by decide +kernel) (by decide +kernel) rfl T850,
    PublishedFull.of_table (stencil models[8]! 852) P851 W851 B851
      (by decide +kernel) (by decide +kernel) rfl T851,
    PublishedFull.of_table (stencil models[8]! 6684) P852 W852 B852
      (by decide +kernel) (by decide +kernel) rfl T852,
    PublishedFull.of_table (stencil models[8]! 1068) P853 W853 B853
      (by decide +kernel) (by decide +kernel) rfl T853,
    PublishedFull.of_table (stencil models[8]! 6900) P854 W854 B854
      (by decide +kernel) (by decide +kernel) rfl T854,
    PublishedFull.of_table (stencil models[8]! 7386) P855 W855 B855
      (by decide +kernel) (by decide +kernel) rfl T855,
    PublishedFull.of_table (stencil models[8]! 1086) P856 W856 B856
      (by decide +kernel) (by decide +kernel) rfl T856,
    fun _ absent => by cases absent⟩

end Seven.GateG1.Full8Page0
