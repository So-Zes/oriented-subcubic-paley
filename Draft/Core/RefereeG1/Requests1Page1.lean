module

public import Draft.Core.GatePublishedPlan
public import Draft.Parts.Tables.GateG1_07
public import Draft.Parts.Tables.GateG1_08
public import Draft.Parts.Tables.GateG1_09

@[expose] public section

/-! # Published gate rows and their adjacent exterior requests -/

namespace Seven.GateG1.Requests1Page1

open GateSheet GateBits

def codes : List Nat := [831, 49, 130, 346, 832, 370, 856, 372, 858, 1074, 1098, 139, 145, 379, 865, 67, 148, 382, 868, 388, 874, 1108, 390, 876, 1116, 175, 193, 409, 895, 199, 415, 901, 433, 919, 201, 417, 903, 435, 921, 441]

theorem rows : ∀ w ∈ codes, Published.Row (stencil models[1]! w) := by
  simp only [codes, List.forall_mem_cons]
  exact ⟨
    Or.inl (PublishedFull.of_table (stencil models[1]! 831) P165 W165 B165
      (by decide +kernel) (by decide +kernel) rfl T165),
    Or.inl (PublishedFull.of_table (stencil models[1]! 49) P166 W166 B166
      (by decide +kernel) (by decide +kernel) rfl T166),
    Or.inl (PublishedFull.of_table (stencil models[1]! 130) P167 W167 B167
      (by decide +kernel) (by decide +kernel) rfl T167),
    Or.inl (PublishedFull.of_table (stencil models[1]! 346) P168 W168 B168
      (by decide +kernel) (by decide +kernel) rfl T168),
    Or.inl (PublishedFull.of_table (stencil models[1]! 832) P169 W169 B169
      (by decide +kernel) (by decide +kernel) rfl T169),
    Published.Row.of_plan (stencil models[1]! 370) P170 W170 B170 S170
      (by decide +kernel) (by decide +kernel) T170 plan170 (by decide +kernel),
    Or.inl (PublishedFull.of_table (stencil models[1]! 856) P171 W171 B171
      (by decide +kernel) (by decide +kernel) rfl T171),
    Or.inl (PublishedFull.of_table (stencil models[1]! 372) P172 W172 B172
      (by decide +kernel) (by decide +kernel) rfl T172),
    Or.inl (PublishedFull.of_table (stencil models[1]! 858) P173 W173 B173
      (by decide +kernel) (by decide +kernel) rfl T173),
    Published.Row.of_plan (stencil models[1]! 1074) P174 W174 B174 S174
      (by decide +kernel) (by decide +kernel) T174 plan174 (by decide +kernel),
    Published.Row.of_plan (stencil models[1]! 1098) P175 W175 B175 S175
      (by decide +kernel) (by decide +kernel) T175 plan175 (by decide +kernel),
    Or.inl (PublishedFull.of_table (stencil models[1]! 139) P176 W176 B176
      (by decide +kernel) (by decide +kernel) rfl T176),
    Or.inl (PublishedFull.of_table (stencil models[1]! 145) P177 W177 B177
      (by decide +kernel) (by decide +kernel) rfl T177),
    Or.inl (PublishedFull.of_table (stencil models[1]! 379) P178 W178 B178
      (by decide +kernel) (by decide +kernel) rfl T178),
    Or.inl (PublishedFull.of_table (stencil models[1]! 865) P179 W179 B179
      (by decide +kernel) (by decide +kernel) rfl T179),
    Or.inl (PublishedFull.of_table (stencil models[1]! 67) P180 W180 B180
      (by decide +kernel) (by decide +kernel) rfl T180),
    Or.inl (PublishedFull.of_table (stencil models[1]! 148) P181 W181 B181
      (by decide +kernel) (by decide +kernel) rfl T181),
    Or.inl (PublishedFull.of_table (stencil models[1]! 382) P182 W182 B182
      (by decide +kernel) (by decide +kernel) rfl T182),
    Or.inl (PublishedFull.of_table (stencil models[1]! 868) P183 W183 B183
      (by decide +kernel) (by decide +kernel) rfl T183),
    Or.inl (PublishedFull.of_table (stencil models[1]! 388) P184 W184 B184
      (by decide +kernel) (by decide +kernel) rfl T184),
    Or.inl (PublishedFull.of_table (stencil models[1]! 874) P185 W185 B185
      (by decide +kernel) (by decide +kernel) rfl T185),
    Published.Row.of_plan (stencil models[1]! 1108) P186 W186 B186 S186
      (by decide +kernel) (by decide +kernel) T186 plan186 (by decide +kernel),
    Published.Row.of_plan (stencil models[1]! 390) P187 W187 B187 S187
      (by decide +kernel) (by decide +kernel) T187 plan187 (by decide +kernel),
    Published.Row.of_plan (stencil models[1]! 876) P188 W188 B188 S188
      (by decide +kernel) (by decide +kernel) T188 plan188 (by decide +kernel),
    Published.Row.of_plan (stencil models[1]! 1116) P189 W189 B189 S189
      (by decide +kernel) (by decide +kernel) T189 plan189 (by decide +kernel),
    Or.inl (PublishedFull.of_table (stencil models[1]! 175) P190 W190 B190
      (by decide +kernel) (by decide +kernel) rfl T190),
    Or.inl (PublishedFull.of_table (stencil models[1]! 193) P191 W191 B191
      (by decide +kernel) (by decide +kernel) rfl T191),
    Or.inl (PublishedFull.of_table (stencil models[1]! 409) P192 W192 B192
      (by decide +kernel) (by decide +kernel) rfl T192),
    Or.inl (PublishedFull.of_table (stencil models[1]! 895) P193 W193 B193
      (by decide +kernel) (by decide +kernel) rfl T193),
    Or.inl (PublishedFull.of_table (stencil models[1]! 199) P194 W194 B194
      (by decide +kernel) (by decide +kernel) rfl T194),
    Or.inl (PublishedFull.of_table (stencil models[1]! 415) P195 W195 B195
      (by decide +kernel) (by decide +kernel) rfl T195),
    Or.inl (PublishedFull.of_table (stencil models[1]! 901) P196 W196 B196
      (by decide +kernel) (by decide +kernel) rfl T196),
    Or.inl (PublishedFull.of_table (stencil models[1]! 433) P197 W197 B197
      (by decide +kernel) (by decide +kernel) rfl T197),
    Or.inl (PublishedFull.of_table (stencil models[1]! 919) P198 W198 B198
      (by decide +kernel) (by decide +kernel) rfl T198),
    Published.Row.of_plan (stencil models[1]! 201) P199 W199 B199 S199
      (by decide +kernel) (by decide +kernel) T199 plan199 (by decide +kernel),
    Or.inl (PublishedFull.of_table (stencil models[1]! 417) P200 W200 B200
      (by decide +kernel) (by decide +kernel) rfl T200),
    Or.inl (PublishedFull.of_table (stencil models[1]! 903) P201 W201 B201
      (by decide +kernel) (by decide +kernel) rfl T201),
    Or.inl (PublishedFull.of_table (stencil models[1]! 435) P202 W202 B202
      (by decide +kernel) (by decide +kernel) rfl T202),
    Or.inl (PublishedFull.of_table (stencil models[1]! 921) P203 W203 B203
      (by decide +kernel) (by decide +kernel) rfl T203),
    Or.inl (PublishedFull.of_table (stencil models[1]! 441) P204 W204 B204
      (by decide +kernel) (by decide +kernel) rfl T204),
    fun _ absent => by cases absent⟩

end Seven.GateG1.Requests1Page1
