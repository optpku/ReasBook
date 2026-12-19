/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap02.Theorem_2_26.ResidualBounds

/-! # Rational bounds on fourteen stages of the original trajectory -/

noncomputable section
namespace TypeIResidual

open scoped Gradient MinGradientNormAlongIterates

/- Bounds are ordered as reciprocal weight, iterate, centre and extrapolation.
Each consecutive pair gives the lower and upper endpoints. -/
def row0 : Cell :=
  ⟨1.2637625, 1.2637628, 9.95, 9.95,
    9.95, 9.95, 9.9499999, 9.9500001⟩

theorem step0 : Holds 0 row0 := by
  apply first
  norm_num [row0, Cell.Start, start, Cell.Ready]

def row1 : Cell :=
  ⟨1.8590788, 1.8590794, 7.9499998, 7.9500002,
    8.686237, 8.6862376, 8.3460221, 8.346023⟩

theorem step1 : Holds 1 row1 := by
  apply Holds.moveRight step0
  norm_num [row1, row0, Cell.MoveRight, Cell.Right, Cell.Next, Cell.Ready]

def row2 : Cell :=
  ⟨2.4251424, 2.4251433, 6.346022, 6.3460232,
    6.8271575, 6.8271589, 6.5444165, 6.5444182⟩

theorem step2 : Holds 2 row2 := by
  apply Holds.moveRight step1
  norm_num [row2, row1, Cell.MoveRight, Cell.Right, Cell.Next, Cell.Ready]

def row3 : Cell :=
  ⟨2.9761492, 2.9761504, 4.5444164, 4.5444183,
    4.4020141, 4.4020166, 4.4965684, 4.4965708⟩

theorem step3 : Holds 3 row3 := by
  apply Holds.moveRight step2
  norm_num [row3, row2, Cell.MoveRight, Cell.Right, Cell.Next, Cell.Ready]

def row4 : Cell :=
  ⟨3.5178574, 3.5178589, 2.4965683, 2.4965709,
    1.4258635, 1.4258675, 2.1922054, 2.1922088⟩

theorem step4 : Holds 4 row4 := by
  apply Holds.moveRight step3
  norm_num [row4, row3, Cell.MoveRight, Cell.Right, Cell.Next, Cell.Ready]

def row5 : Cell :=
  ⟨4.0532126, 4.0532144, 0.1922053, 0.1922089,
    -2.0919955, -2.0919897, -0.371348, -0.3713433⟩

theorem step5 : Holds 5 row5 := by
  apply Holds.moveRight step4
  norm_num [row5, row4, Cell.MoveRight, Cell.Right, Cell.Next, Cell.Ready]

def row6 : Cell :=
  ⟨4.5839357, 4.5839378, -0.3046815, -0.3046765,
    -1.9568886, -1.9568824, -0.6651158, -0.6651101⟩

theorem step6 : Holds 6 row6 := by
  apply Holds.cross step5
  norm_num [row6, row5, Cell.Cross, Cell.Negative, c, Cell.Next, Cell.Ready]

def row7 : Cell :=
  ⟨5.1111241, 5.1111264, -0.2713483, -0.271343,
    -1.8040909, -1.8040843, -0.5712321, -0.5712261⟩

theorem step7 : Holds 7 row7 := by
  apply Holds.moveLeft step6
  norm_num [row7, row6, Cell.MoveLeft, Cell.Left, Cell.Negative, c, Cell.Next, Cell.Ready]

def row8 : Cell :=
  ⟨5.6355222, 5.6355248, -0.2380151, -0.2380095,
    -1.6337202, -1.6337133, -0.4856773, -0.4856711⟩

theorem step8 : Holds 8 row8 := by
  apply Holds.moveLeft step7
  norm_num [row8, row7, Cell.MoveLeft, Cell.Left, Cell.Negative, c, Cell.Next, Cell.Ready]

def row9 : Cell :=
  ⟨6.1576593, 6.1576622, -0.2046819, -0.204676,
    -1.4458696, -1.4458623, -0.4062502, -0.4062436⟩

theorem step9 : Holds 9 row9 := by
  apply Holds.moveLeft step8
  norm_num [row9, row8, Cell.MoveLeft, Cell.Left, Cell.Negative, c, Cell.Next, Cell.Ready]

def row10 : Cell :=
  ⟨6.6779257, 6.6779289, -0.1713487, -0.1713425,
    -1.2406144, -1.2406067, -0.3314683, -0.3314615⟩

theorem step10 : Holds 10 row10 := by
  apply Holds.moveLeft step9
  norm_num [row10, row9, Cell.MoveLeft, Cell.Left, Cell.Negative, c, Cell.Next, Cell.Ready]

def row11 : Cell :=
  ⟨7.1966178, 7.1966213, -0.1380155, -0.138009,
    -1.018017, -1.0180089, -0.2602955, -0.2602884⟩

theorem step11 : Holds 11 row11 := by
  apply Holds.moveLeft step10
  norm_num [row11, row10, Cell.MoveLeft, Cell.Left, Cell.Negative, c, Cell.Next, Cell.Ready]

def row12 : Cell :=
  ⟨7.713966, 7.7139698, -0.1046823, -0.1046755,
    -0.7781299, -0.7781214, -0.1919848, -0.1919775⟩

theorem step12 : Holds 12 row12 := by
  apply Holds.moveLeft step11
  norm_num [row12, row11, Cell.MoveLeft, Cell.Left, Cell.Negative, c, Cell.Next, Cell.Ready]

def row13 : Cell :=
  ⟨8.2301532, 8.2301573, -0.0713491, -0.071342,
    -0.5209979, -0.5209889, -0.1259836, -0.1259759⟩

theorem step13 : Holds 13 row13 := by
  apply Holds.moveLeft step12
  norm_num [row13, row12, Cell.MoveLeft, Cell.Left, Cell.Negative, c, Cell.Next, Cell.Ready]

end TypeIResidual
