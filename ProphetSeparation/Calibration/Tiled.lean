module

public import ProphetSeparation.Calibration.Tile3
public import ProphetSeparation.Calibration.Tile4
public import ProphetSeparation.Calibration.Tile5
public import ProphetSeparation.Calibration.Tile6
public import ProphetSeparation.Calibration.Tile7
public import ProphetSeparation.Calibration.Tile8
public import ProphetSeparation.Calibration.Tile9
public import ProphetSeparation.Calibration.Tile10
public import ProphetSeparation.Calibration.Tile11
public import ProphetSeparation.Calibration.Tile12
public import ProphetSeparation.Calibration.Tile13
public import ProphetSeparation.Calibration.Tile14
public import ProphetSeparation.Calibration.Tile15
public import ProphetSeparation.Calibration.Tile16
public import ProphetSeparation.Calibration.Tile17
public import ProphetSeparation.Calibration.Tile18
public import ProphetSeparation.Calibration.Tile19
public import ProphetSeparation.Calibration.Tile20
public import ProphetSeparation.Calibration.Tile21
public import ProphetSeparation.Calibration.Tile22
public import ProphetSeparation.Calibration.Tile23
public import ProphetSeparation.Calibration.Tile24
public import ProphetSeparation.Calibration.Tile25
public import ProphetSeparation.Calibration.Tile26
public import ProphetSeparation.Calibration.Tile27
public import ProphetSeparation.Calibration.Tile28
public import ProphetSeparation.Calibration.Tile29
public import ProphetSeparation.Calibration.Tile30
public import ProphetSeparation.Calibration.Tile31
public import ProphetSeparation.Calibration.Tile32
public import ProphetSeparation.Calibration.Tile33
public import ProphetSeparation.Calibration.Tile34
public import ProphetSeparation.Calibration.Tile35
public import ProphetSeparation.Calibration.Tile36
public import ProphetSeparation.Calibration.Tile37
public import ProphetSeparation.Calibration.Tile38
public import ProphetSeparation.Calibration.Tile39
public import ProphetSeparation.Calibration.Tile40
public import ProphetSeparation.Calibration.Tile41
public import ProphetSeparation.Calibration.Tile42
public import ProphetSeparation.Calibration.Tile43
public import ProphetSeparation.Calibration.Tile44
public import ProphetSeparation.Calibration.Tile45
public import ProphetSeparation.Calibration.Tile46
public import ProphetSeparation.Calibration.Tile47
public import ProphetSeparation.Calibration.Tile48
public import ProphetSeparation.Calibration.Tile49
public import ProphetSeparation.Calibration.Tile50
public import ProphetSeparation.Calibration.Tile51
public import ProphetSeparation.Calibration.Tile52
public import ProphetSeparation.Calibration.Tile53
public import ProphetSeparation.Calibration.Tile54
public import ProphetSeparation.Calibration.Tile55
public import ProphetSeparation.Calibration.Tile56
public import ProphetSeparation.Calibration.Tile57
public import ProphetSeparation.Calibration.Tile58
public import ProphetSeparation.Calibration.Tile59
public import ProphetSeparation.Calibration.Tile60
public import ProphetSeparation.Calibration.Tile61
public import ProphetSeparation.Calibration.Tile62
public import ProphetSeparation.Calibration.Tile63
public import ProphetSeparation.Calibration.Tile64

/-!
# All crossing slabs above the short interval

Generated certificate data; every inequality is checked by the Lean kernel.
-/

@[expose] public section

namespace ProphetSeparation.Calibration.Grid

set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

/-- Every row and column check used in one crossing slab. -/
def Evidence (i : Nat) : Prop :=
  ∃ a d e, tiles i 0 a d e = true ∧ a.all (fun x ↦ x.all 0 columns) = true ∧
    d.all (fun x ↦ x.valid primitives) = true ∧ e.all (fun x ↦ x.valid primitives) = true

/-- Consecutive slabs beginning at the indicated index. -/
def Consecutive (i : Nat) : Nat → Prop
  | 0 => True
  | n+1 => Evidence i ∧ Consecutive (i+1) n

theorem all_slabs : Consecutive 2 62 :=
  ⟨
    ⟨slab3, row2, row3, tile3_valid, slab3_valid,
      row2_valid, row3_valid⟩,
    ⟨slab4, row3, row4, tile4_valid, slab4_valid,
      row3_valid, row4_valid⟩,
    ⟨slab5, row4, row5, tile5_valid, slab5_valid,
      row4_valid, row5_valid⟩,
    ⟨slab6, row5, row6, tile6_valid, slab6_valid,
      row5_valid, row6_valid⟩,
    ⟨slab7, row6, row7, tile7_valid, slab7_valid,
      row6_valid, row7_valid⟩,
    ⟨slab8, row7, row8, tile8_valid, slab8_valid,
      row7_valid, row8_valid⟩,
    ⟨slab9, row8, row9, tile9_valid, slab9_valid,
      row8_valid, row9_valid⟩,
    ⟨slab10, row9, row10, tile10_valid, slab10_valid,
      row9_valid, row10_valid⟩,
    ⟨slab11, row10, row11, tile11_valid, slab11_valid,
      row10_valid, row11_valid⟩,
    ⟨slab12, row11, row12, tile12_valid, slab12_valid,
      row11_valid, row12_valid⟩,
    ⟨slab13, row12, row13, tile13_valid, slab13_valid,
      row12_valid, row13_valid⟩,
    ⟨slab14, row13, row14, tile14_valid, slab14_valid,
      row13_valid, row14_valid⟩,
    ⟨slab15, row14, row15, tile15_valid, slab15_valid,
      row14_valid, row15_valid⟩,
    ⟨slab16, row15, row16, tile16_valid, slab16_valid,
      row15_valid, row16_valid⟩,
    ⟨slab17, row16, row17, tile17_valid, slab17_valid,
      row16_valid, row17_valid⟩,
    ⟨slab18, row17, row18, tile18_valid, slab18_valid,
      row17_valid, row18_valid⟩,
    ⟨slab19, row18, row19, tile19_valid, slab19_valid,
      row18_valid, row19_valid⟩,
    ⟨slab20, row19, row20, tile20_valid, slab20_valid,
      row19_valid, row20_valid⟩,
    ⟨slab21, row20, row21, tile21_valid, slab21_valid,
      row20_valid, row21_valid⟩,
    ⟨slab22, row21, row22, tile22_valid, slab22_valid,
      row21_valid, row22_valid⟩,
    ⟨slab23, row22, row23, tile23_valid, slab23_valid,
      row22_valid, row23_valid⟩,
    ⟨slab24, row23, row24, tile24_valid, slab24_valid,
      row23_valid, row24_valid⟩,
    ⟨slab25, row24, row25, tile25_valid, slab25_valid,
      row24_valid, row25_valid⟩,
    ⟨slab26, row25, row26, tile26_valid, slab26_valid,
      row25_valid, row26_valid⟩,
    ⟨slab27, row26, row27, tile27_valid, slab27_valid,
      row26_valid, row27_valid⟩,
    ⟨slab28, row27, row28, tile28_valid, slab28_valid,
      row27_valid, row28_valid⟩,
    ⟨slab29, row28, row29, tile29_valid, slab29_valid,
      row28_valid, row29_valid⟩,
    ⟨slab30, row29, row30, tile30_valid, slab30_valid,
      row29_valid, row30_valid⟩,
    ⟨slab31, row30, row31, tile31_valid, slab31_valid,
      row30_valid, row31_valid⟩,
    ⟨slab32, row31, row32, tile32_valid, slab32_valid,
      row31_valid, row32_valid⟩,
    ⟨slab33, row32, row33, tile33_valid, slab33_valid,
      row32_valid, row33_valid⟩,
    ⟨slab34, row33, row34, tile34_valid, slab34_valid,
      row33_valid, row34_valid⟩,
    ⟨slab35, row34, row35, tile35_valid, slab35_valid,
      row34_valid, row35_valid⟩,
    ⟨slab36, row35, row36, tile36_valid, slab36_valid,
      row35_valid, row36_valid⟩,
    ⟨slab37, row36, row37, tile37_valid, slab37_valid,
      row36_valid, row37_valid⟩,
    ⟨slab38, row37, row38, tile38_valid, slab38_valid,
      row37_valid, row38_valid⟩,
    ⟨slab39, row38, row39, tile39_valid, slab39_valid,
      row38_valid, row39_valid⟩,
    ⟨slab40, row39, row40, tile40_valid, slab40_valid,
      row39_valid, row40_valid⟩,
    ⟨slab41, row40, row41, tile41_valid, slab41_valid,
      row40_valid, row41_valid⟩,
    ⟨slab42, row41, row42, tile42_valid, slab42_valid,
      row41_valid, row42_valid⟩,
    ⟨slab43, row42, row43, tile43_valid, slab43_valid,
      row42_valid, row43_valid⟩,
    ⟨slab44, row43, row44, tile44_valid, slab44_valid,
      row43_valid, row44_valid⟩,
    ⟨slab45, row44, row45, tile45_valid, slab45_valid,
      row44_valid, row45_valid⟩,
    ⟨slab46, row45, row46, tile46_valid, slab46_valid,
      row45_valid, row46_valid⟩,
    ⟨slab47, row46, row47, tile47_valid, slab47_valid,
      row46_valid, row47_valid⟩,
    ⟨slab48, row47, row48, tile48_valid, slab48_valid,
      row47_valid, row48_valid⟩,
    ⟨slab49, row48, row49, tile49_valid, slab49_valid,
      row48_valid, row49_valid⟩,
    ⟨slab50, row49, row50, tile50_valid, slab50_valid,
      row49_valid, row50_valid⟩,
    ⟨slab51, row50, row51, tile51_valid, slab51_valid,
      row50_valid, row51_valid⟩,
    ⟨slab52, row51, row52, tile52_valid, slab52_valid,
      row51_valid, row52_valid⟩,
    ⟨slab53, row52, row53, tile53_valid, slab53_valid,
      row52_valid, row53_valid⟩,
    ⟨slab54, row53, row54, tile54_valid, slab54_valid,
      row53_valid, row54_valid⟩,
    ⟨slab55, row54, row55, tile55_valid, slab55_valid,
      row54_valid, row55_valid⟩,
    ⟨slab56, row55, row56, tile56_valid, slab56_valid,
      row55_valid, row56_valid⟩,
    ⟨slab57, row56, row57, tile57_valid, slab57_valid,
      row56_valid, row57_valid⟩,
    ⟨slab58, row57, row58, tile58_valid, slab58_valid,
      row57_valid, row58_valid⟩,
    ⟨slab59, row58, row59, tile59_valid, slab59_valid,
      row58_valid, row59_valid⟩,
    ⟨slab60, row59, row60, tile60_valid, slab60_valid,
      row59_valid, row60_valid⟩,
    ⟨slab61, row60, row61, tile61_valid, slab61_valid,
      row60_valid, row61_valid⟩,
    ⟨slab62, row61, row62, tile62_valid, slab62_valid,
      row61_valid, row62_valid⟩,
    ⟨slab63, row62, row63, tile63_valid, slab63_valid,
      row62_valid, row63_valid⟩,
    ⟨slab64, row63, row64, tile64_valid, slab64_valid,
      row63_valid, row64_valid⟩,
    trivial⟩

end ProphetSeparation.Calibration.Grid
