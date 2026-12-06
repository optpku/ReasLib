/-
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Books/ComputationalMethodsInverseProblems_Vogel_2002/README.md (Contributors).
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.SingularValues
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import ReasLib.Analysis.Matrix.SingularConditionNumber

/-!
# Condition numbers in Vogel's inverse problems

The condition number divides the largest singular value by the smallest positive
one. For positive-definite matrices it is the ratio of the real spectral extrema.
-/

universe u

/- vogel | Chap03.Definition_3_4 | ComputationalMethodsInverseProblems_Vogel_2002.Chap03.Definition_3_4.ConditionNumber -/
#check (_root_.Matrix.conditionNumber :
  ∀ {n : Type u} [Fintype n] [DecidableEq n], (A : Matrix n n ℝ) → A ≠ 0 → ℝ)

#check (_root_.Matrix.posDefConditionNumber :
  ∀ {n : Type u} [Fintype n] [DecidableEq n] [Nonempty n], (A : Matrix n n ℝ) → A.PosDef → ℝ)

#check (_root_.Matrix.conditionNumber_eq_singularValueRatio :
  ∀ {n : Type u} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ) (hA : A ≠ 0),
    A.conditionNumber hA =
      A.toEuclideanLin.singularValues 0 /
        A.toEuclideanLin.singularValues (Module.finrank ℝ A.toEuclideanLin.range - 1))

#check (_root_.Matrix.posDefConditionNumber_eq_conditionNumber :
  ∀ {n : Type u} [Fintype n] [DecidableEq n] [Nonempty n] (A : Matrix n n ℝ) (hA : A.PosDef),
    A.posDefConditionNumber hA = A.conditionNumber hA.isUnit.ne_zero)

#check (_root_.Matrix.conditionNumber_eq_spectralExtrema_of_posDef :
  ∀ {n : Type u} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ) (hA : A ≠ 0),
    A.PosDef → A.conditionNumber hA = sSup (spectrum ℝ A) / sInf (spectrum ℝ A))

#check (_root_.Matrix.posDefConditionNumber_eq_spectralExtrema :
  ∀ {n : Type u} [Fintype n] [DecidableEq n] [Nonempty n] (A : Matrix n n ℝ) (hA : A.PosDef),
    A.posDefConditionNumber hA = sSup (spectrum ℝ A) / sInf (spectrum ℝ A))
