/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, ReasBook, Yifan Bai, Wanli Ma, Zichen Wang
Integration reference: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.SingularValues
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
import ReasLib.Analysis.InnerProductSpace.SingularValues
import ReasLib.Analysis.Matrix.SpectrumExtrema

/-!
# Singular-value condition numbers of real matrices

For a nonzero square real matrix, the condition number is the ratio of the largest
singular value to the smallest positive singular value. For a positive-definite
matrix this is also the ratio of the largest to the smallest real spectral value.
-/

public section

noncomputable section

namespace Matrix

universe u

variable {n : Type u} [Fintype n] [DecidableEq n]

/-- The condition number of a nonzero real matrix, defined as the ratio of its
largest singular value to its smallest nonzero singular value. -/
def conditionNumber (A : Matrix n n ℝ) (hA : A ≠ 0) : ℝ :=
  let _ : A ≠ 0 := hA
  A.toEuclideanLin.singularValues 0 /
    A.toEuclideanLin.singularValues (Module.finrank ℝ A.toEuclideanLin.range - 1)

/-- The condition number of a positive-definite real matrix. The nonzero witness
needed by `Matrix.conditionNumber` is discharged from positive definiteness once
the index type is nonempty. -/
def posDefConditionNumber [Nonempty n] (A : Matrix n n ℝ) (hA : A.PosDef) : ℝ :=
  A.conditionNumber hA.isUnit.ne_zero

/-- Rewrites `conditionNumber` as the ratio of the extremal nonzero singular
values of `A.toEuclideanLin`. -/
theorem conditionNumber_eq_singularValueRatio (A : Matrix n n ℝ) (hA : A ≠ 0) :
    A.conditionNumber hA =
      A.toEuclideanLin.singularValues 0 /
        A.toEuclideanLin.singularValues (Module.finrank ℝ A.toEuclideanLin.range - 1) := by
  -- Unfold the definition of the condition number.
  rfl

/-- `Matrix.posDefConditionNumber` is the usual condition number specialized to
positive-definite matrices. -/
theorem posDefConditionNumber_eq_conditionNumber [Nonempty n] (A : Matrix n n ℝ)
    (hA : A.PosDef) :
    A.posDefConditionNumber hA = A.conditionNumber hA.isUnit.ne_zero := by
  simp [Matrix.posDefConditionNumber]

/-- For a positive-definite real matrix, the condition number is the ratio of
the largest and smallest spectral values. -/
theorem conditionNumber_eq_spectralExtrema_of_posDef (A : Matrix n n ℝ) (hA : A ≠ 0)
    (hspd : A.PosDef) :
    A.conditionNumber hA = sSup (spectrum ℝ A) / sInf (spectrum ℝ A) := by
  have hcard : 0 < Fintype.card n := by
    refine Nat.pos_of_ne_zero ?_
    intro hzero
    have hEmpty : IsEmpty n := Fintype.card_eq_zero_iff.mp hzero
    apply hA
    ext i
    exact (hEmpty.false i).elim
  let T := A.toEuclideanLin
  have hT : T.IsPositive := isPositive_toEuclideanLin_iff.2 hspd.posSemidef
  have hspec : spectrum ℝ A =
      Set.range (fun i : Fin (Module.finrank ℝ (EuclideanSpace ℝ n)) ↦ T.singularValues i) := by
    rw [← spectrum_toLpLin (A := A) 2]
    exact T.spectrum_eq_range_singularValues_of_isPositive hT
  have hdim : 0 < Module.finrank ℝ (EuclideanSpace ℝ n) := by
    simpa only [finrank_euclideanSpace] using hcard
  have hinj : Function.Injective T := by
    exact (Module.End.isUnit_iff T).1
      (hspd.isUnit.map
        (Matrix.toLinAlgEquiv (EuclideanSpace.basisFun n ℝ).toBasis).toMonoidHom) |>.1
  have hrank : Module.finrank ℝ T.range = Module.finrank ℝ (EuclideanSpace ℝ n) :=
    LinearMap.finrank_range_of_inj hinj
  have hmax : IsGreatest (spectrum ℝ A) (T.singularValues 0) := by
    rw [hspec]
    refine ⟨⟨⟨0, hdim⟩, rfl⟩, ?_⟩
    rintro _ ⟨i, rfl⟩
    exact T.singularValues_antitone (Nat.zero_le i)
  have hmin : IsLeast (spectrum ℝ A)
      (T.singularValues (Module.finrank ℝ T.range - 1)) := by
    rw [hspec, hrank]
    refine ⟨⟨⟨Module.finrank ℝ (EuclideanSpace ℝ n) - 1, Nat.sub_lt hdim (by decide)⟩, rfl⟩, ?_⟩
    rintro _ ⟨i, rfl⟩
    exact T.singularValues_antitone (Nat.le_sub_one_of_lt i.isLt)
  rw [hmax.csSup_eq, hmin.csInf_eq]
  rfl

/-- For a positive-definite real matrix, `Matrix.posDefConditionNumber` is the
ratio of the largest and smallest spectral values. -/
theorem posDefConditionNumber_eq_spectralExtrema [Nonempty n] (A : Matrix n n ℝ)
    (hA : A.PosDef) :
    A.posDefConditionNumber hA = sSup (spectrum ℝ A) / sInf (spectrum ℝ A) := by
  exact A.conditionNumber_eq_spectralExtrema_of_posDef hA.isUnit.ne_zero hA

/-- For a positive-definite matrix on a nonempty index type, the contraction
factor `(κ - 1) / (κ + 1)` formed from its condition number `κ` lies in `[0, 1)`. -/
theorem posDefConditionRatio_nonneg_lt_one
    (A : Matrix n n ℝ) [Nonempty n] (hA : A.PosDef) :
    0 ≤ (A.posDefConditionNumber hA - 1) / (A.posDefConditionNumber hA + 1) ∧
      (A.posDefConditionNumber hA - 1) / (A.posDefConditionNumber hA + 1) < 1 := by
  have hmin : 0 < sInf (spectrum ℝ A) := by
    simpa only [Matrix.lambdaMin_eq_sInf_spectrum] using Matrix.lambdaMin_pos_of_posDef A hA
  have horder : sInf (spectrum ℝ A) ≤ sSup (spectrum ℝ A) :=
    csInf_le_csSup (Matrix.realSpectrum_nonempty A hA.isHermitian)
      A.finite_real_spectrum.bddBelow A.finite_real_spectrum.bddAbove
  have hκ : 1 ≤ A.posDefConditionNumber hA := by
    rw [A.posDefConditionNumber_eq_spectralExtrema hA]
    exact (one_le_div hmin).2 horder
  have hden : 0 < A.posDefConditionNumber hA + 1 :=
    add_pos (zero_lt_one.trans_le hκ) zero_lt_one
  exact ⟨div_nonneg (sub_nonneg.mpr hκ) hden.le,
    (div_lt_one hden).2 (sub_lt_self _ zero_lt_one |>.trans (lt_add_of_pos_right _ zero_lt_one))⟩

end Matrix
