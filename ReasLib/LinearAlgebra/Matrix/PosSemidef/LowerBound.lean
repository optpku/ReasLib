/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Complex.Order
public import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.Complex.Basic
import Mathlib.Basic.Complex.BigOperators
import Mathlib.Tactic.Ring

/-!
# Quadratic lower bounds from positive semidefinite shifts

If `M - a • 1` is positive semidefinite for a complex matrix `M` and real
`a`, the real part of `xᴴ M x` is at least `a` times the sum of the squared
norms of the coordinates of `x`. Every smaller shift `b ≤ a` also leaves
`M - b • 1` positive semidefinite, by adding the nonnegative scalar matrix
`(a - b) • 1`.
-/

public section

open scoped BigOperators ComplexConjugate ComplexOrder

namespace Matrix

/-- If subtracting a real scalar multiple of the identity leaves a positive semidefinite matrix,
the real part of its original quadratic evaluation bounds that scalar times the sum of the
vector's squared coordinate norms. -/
theorem re_dotProduct_mulVec_ge_of_posSemidef_sub_smul_one {n : Type*}
    [Fintype n] [DecidableEq n] {M : Matrix n n ℂ} {a : ℝ}
    (hM : (M - (a : ℂ) • (1 : Matrix n n ℂ)).PosSemidef) (x : n → ℂ) :
    a * (∑ i, Complex.normSq (x i)) ≤ (star x ⬝ᵥ M.mulVec x).re := by
  have h := (Complex.nonneg_iff.mp (hM.dotProduct_mulVec_nonneg x)).1
  have hnorm : star x ⬝ᵥ x = ((∑ i, Complex.normSq (x i) : ℝ) : ℂ) := by
    simp only [dotProduct, Pi.star_apply, Complex.star_def, ← Complex.normSq_eq_conj_mul_self,
      Complex.ofReal_sum]
  rw [sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul, hnorm,
    smul_eq_mul, ← Complex.ofReal_mul, Complex.sub_re, Complex.ofReal_re] at h
  exact sub_nonneg.mp h

/-- If subtracting `a` times the identity leaves a complex matrix positive
semidefinite, then subtracting `b` times the identity also does so for any
real `b ≤ a`. -/
theorem PosSemidef.sub_real_smul_one_of_le {n : Type*} [DecidableEq n]
    {A : Matrix n n ℂ} {a b : ℝ}
    (hA : (A - (a : ℂ) • (1 : Matrix n n ℂ)).PosSemidef)
    (hab : b ≤ a) :
    (A - (b : ℂ) • (1 : Matrix n n ℂ)).PosSemidef := by
  have hI := (Matrix.PosSemidef.one (n := n) (R := ℂ)).smul
    (Complex.zero_le_real.mpr (sub_nonneg.mpr hab))
  convert! hA.add hI using 1
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  simp only [Complex.ofReal_sub]
  ring

end Matrix
