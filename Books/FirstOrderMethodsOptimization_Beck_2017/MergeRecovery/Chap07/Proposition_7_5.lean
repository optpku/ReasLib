import FirstOrderMethodsOptimization_Beck_2017.Chap01.Definition_1_18
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Definition_2_6
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Definition_2_7
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Example_2_6
import FirstOrderMethodsOptimization_Beck_2017.Chap04.Definition_4_2
import FirstOrderMethodsOptimization_Beck_2017.Chap04.Theorem_4_1
import FirstOrderMethodsOptimization_Beck_2017.Chap04.Theorem_4_15
import FirstOrderMethodsOptimization_Beck_2017.Chap06.Theorem_6_24
import FirstOrderMethodsOptimization_Beck_2017.Chap07.Definition_7_15
import FirstOrderMethodsOptimization_Beck_2017.Chap07.Definition_7_8
import FirstOrderMethodsOptimization_Beck_2017.Chap07.Definition_7_9
import FirstOrderMethodsOptimization_Beck_2017.Chap07.Proposition_7_5
import FirstOrderMethodsOptimization_Beck_2017.Chap07.Theorem_7_5
import FirstOrderMethodsOptimization_Beck_2017.MergeRecovery.Chap04.Theorem_4_2
import ReasLib.MergeRecovery.PrivateAccess

open InnerProductSpace
open scoped Matrix Matrix.Norms.Frobenius

noncomputable section

section

variable {m n : ℕ}

local notation "𝕄" => Matrix (Fin m) (Fin n) ℝ
local notation "Mₘ" => Matrix (Fin m) (Fin m) ℝ
local notation "Mₙ" => Matrix (Fin n) (Fin n) ℝ
local notation "𝕍" => Fin (min m n) → ℝ

/- The ambient real matrix space is equipped with its Frobenius norm. -/
local instance source0_local_d5217063c1_1 : NormedAddCommGroup 𝕄 := Matrix.frobeniusNormedAddCommGroup

/- The ambient real matrix space is a normed real vector space. -/
local instance source0_local_d5217063c1_2 : NormedSpace ℝ 𝕄 := Matrix.frobeniusNormedSpace

/- The ambient real matrix space is equipped with its Frobenius inner product. -/
local instance source0_local_d5217063c1_3 : InnerProductSpace ℝ 𝕄 := Matrix.frobeniusInnerProductSpace

/- The singular-value coordinate space carries the standard Euclidean seminormed structure. -/
private abbrev source0_vectorSeminormedAddCommGroup : SeminormedAddCommGroup 𝕍 :=
  (1 : Matrix (Fin (min m n)) (Fin (min m n)) ℝ).toSeminormedAddCommGroup
    Matrix.PosDef.one.posSemidef

/- The singular-value coordinate space carries the standard Euclidean normed structure. -/
private abbrev source0_vectorNormedAddCommGroup : NormedAddCommGroup 𝕍 :=
  (1 : Matrix (Fin (min m n)) (Fin (min m n)) ℝ).toNormedAddCommGroup Matrix.PosDef.one

local instance source0_local_d5217063c1_4 : SeminormedAddCommGroup 𝕍 := source0_vectorSeminormedAddCommGroup
local instance source0_local_d5217063c1_5 : NormedAddCommGroup 𝕍 := source0_vectorNormedAddCommGroup
local instance source0_local_d5217063c1_6 : Norm 𝕍 := source0_vectorNormedAddCommGroup.toNorm
local instance source0_local_d5217063c1_7 : PseudoMetricSpace 𝕍 := source0_vectorNormedAddCommGroup.toPseudoMetricSpace
local instance source0_local_d5217063c1_8 : MetricSpace 𝕍 := source0_vectorNormedAddCommGroup.toMetricSpace
local instance source0_local_d5217063c1_9 : UniformSpace 𝕍 := source0_vectorNormedAddCommGroup.toPseudoMetricSpace.toUniformSpace
local instance source0_local_d5217063c1_10 : TopologicalSpace 𝕍 :=
  source0_vectorNormedAddCommGroup.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace

/- The singular-value coordinate space carries the standard Euclidean inner product. -/
local instance source0_local_d5217063c1_11 : InnerProductSpace ℝ 𝕍 :=
  (1 : Matrix (Fin (min m n)) (Fin (min m n)) ℝ).toInnerProductSpace
    Matrix.PosDef.one.posSemidef

/- The singular-value coordinate space is locally compact in its Euclidean geometry. -/
local instance source0_local_d5217063c1_12 : LocallyCompactSpace 𝕍 :=
  LocallyCompactSpace.of_finiteDimensional_of_complete ℝ 𝕍

/- The singular-value coordinate space is proper in its Euclidean geometry. -/
local instance source0_local_d5217063c1_13 : ProperSpace 𝕍 := ProperSpace.of_locallyCompactSpace ℝ

/- The singular-value coordinate space is complete in its Euclidean geometry. -/
local instance source0_local_d5217063c1_14 : CompleteSpace 𝕍 := complete_of_proper

/- The coordinatewise sign pattern attached to a singular-value vector. -/
end
