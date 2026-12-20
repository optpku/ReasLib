/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Matrix.InducedNorm
public import ReasLib.Analysis.Normed.Lp.CoordinateNorm
public import ReasLib.Analysis.Matrix.OperatorNorm
import ReasLib.Analysis.Matrix.Positive
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# Induced ℓᵖ matrix norms

The induced ℓᵖ norm of a real rectangular matrix is the supremum of the ratio
of the output and input ℓᵖ norms over nonzero inputs. In positive input
dimension the maximum is attained on the unit sphere. For an invertible square
matrix, the norm of its inverse is the reciprocal of the minimum on that sphere.

The module proves the maximum absolute column-sum and row-sum formulas for
`p = 1` and `p = ∞`. For `p = 2`, it identifies the norm with the Euclidean
operator norm and, in positive input dimension, with the square root of the
largest eigenvalue of `Aᵀ * A`.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*
  (2006), Chapter 1.
-/

@[expose] public section

open Matrix
open scoped BigOperators Matrix

/-- The induced `ℓ^p` matrix norm associated to the `ℓ^p` vector norms on `ℝ^n` and `ℝ^m`. -/
noncomputable def lpMatrixNorm {m n : ℕ} (p : ENNReal) [Fact (1 ≤ p)] :
    Matrix (Fin m) (Fin n) ℝ → ℝ :=
  inducedMatrixNorm (lpNorm p) (lpNorm p)

/-- Every square induced `ℓ^p` matrix norm is
submultiplicative. -/
instance lpMatrixNorm_isSubmultiplicative {n : ℕ} (p : ENNReal) [Fact (1 ≤ p)]
    :
    MatrixNormSubmultiplicative
      (lpMatrixNorm p : Matrix (Fin n) (Fin n) ℝ → ℝ) := by
  -- This is the square specialization of the generic induced-norm result.
  simpa [lpMatrixNorm] using
    (inducedMatrixNorm_isSubmultiplicative (vectorNorm := lpNorm p))

namespace Matrix

/-- The set of values `‖A *ᵥ x‖ₚ` obtained from unit `ℓ^p` vectors. -/
noncomputable def lpMatrixNormUnitSphereValues {m n : ℕ} (p : ENNReal) [Fact (1 ≤ p)]
    (A : Matrix (Fin m) (Fin n) ℝ) : Set ℝ :=
  {r | ∃ x : Fin n → ℝ, lpNorm p x = 1 ∧ r = lpNorm p (A *ᵥ x)}

/-- Membership in `lpMatrixNormUnitSphereValues` unfolds to a unit `ℓ^p` vector witness. -/
theorem mem_lpMatrixNormUnitSphereValues {m n : ℕ} (p : ENNReal) [Fact (1 ≤ p)]
    (A : Matrix (Fin m) (Fin n) ℝ) (r : ℝ) :
    r ∈ lpMatrixNormUnitSphereValues p A ↔
      ∃ x : Fin n → ℝ, lpNorm p x = 1 ∧ r = lpNorm p (A *ᵥ x) := by
  -- Membership is just the set-builder formula.
  rfl

/-- The induced `ℓ^p` matrix norm is the supremum of the `ℓ^p`
ratio over nonzero vectors. -/
theorem lpMatrixNorm_eq_sup_ratio {m n : ℕ} (p : ENNReal) [Fact (1 ≤ p)]
    (A : Matrix (Fin m) (Fin n) ℝ) :
    lpMatrixNorm p A =
      sSup {r | ∃ x : Fin n → ℝ, x ≠ 0 ∧
        r = lpNorm p (A *ᵥ x) / lpNorm p x} := by
  -- The `ℓ^p` owner is the subordinate norm specialized to `lpNorm`.
  rfl

/-- Normalizing a nonzero vector by its `ℓ^p` norm puts it
on the `ℓ^p` unit sphere. -/
private theorem lpNorm_inv_smul_eq_one {n : ℕ} (p : ENNReal) [Fact (1 ≤ p)]
    {x : Fin n → ℝ} (hx : x ≠ 0) :
    lpNorm p ((lpNorm p x)⁻¹ • x) = 1 := by
  have hx_norm_ne : lpNorm p x ≠ 0 := by
    intro hx_zero
    exact hx ((IsVectorNorm.eq_zero_iff (f := lpNorm p) x).1 hx_zero)
  have hx_norm_pos : 0 < lpNorm p x := by
    exact lt_of_le_of_ne (IsVectorNorm.nonneg (f := lpNorm p) x) (by simpa using hx_norm_ne.symm)
  -- Normalize the vector and use the scalar rule for the `ℓ^p` norm.
  calc
    lpNorm p ((lpNorm p x)⁻¹ • x) = |(lpNorm p x)⁻¹| * lpNorm p x := by
      simpa using IsVectorNorm.smul_eq (f := lpNorm p) (lpNorm p x)⁻¹ x
    _ = 1 := by
      rw [abs_of_nonneg (inv_nonneg.mpr hx_norm_pos.le), inv_mul_cancel₀ hx_norm_ne]

/-- The ratio at a nonzero vector equals the value of
`‖A x‖ₚ` on the normalized `ℓ^p` unit-sphere vector. -/
private theorem lpNorm_mulVec_inv_smul_eq_ratio {m n : ℕ} (p : ENNReal) [Fact (1 ≤ p)]
    (A : Matrix (Fin m) (Fin n) ℝ) {x : Fin n → ℝ} (hx : x ≠ 0) :
    lpNorm p (A *ᵥ ((lpNorm p x)⁻¹ • x)) = lpNorm p (A *ᵥ x) / lpNorm p x := by
  have hx_norm_ne : lpNorm p x ≠ 0 := by
    intro hx_zero
    exact hx ((IsVectorNorm.eq_zero_iff (f := lpNorm p) x).1 hx_zero)
  have hx_norm_pos : 0 < lpNorm p x := by
    exact lt_of_le_of_ne (IsVectorNorm.nonneg (f := lpNorm p) x) (by simpa using hx_norm_ne.symm)
  -- Move the normalizing scalar through `mulVec`, then read the result by absolute homogeneity.
  calc
    lpNorm p (A *ᵥ ((lpNorm p x)⁻¹ • x))
        = lpNorm p ((lpNorm p x)⁻¹ • (A *ᵥ x)) := by rw [Matrix.mulVec_smul]
    _ = |(lpNorm p x)⁻¹| * lpNorm p (A *ᵥ x) := by
          simpa using IsVectorNorm.smul_eq (f := lpNorm p) (lpNorm p x)⁻¹ (A *ᵥ x)
    _ = lpNorm p (A *ᵥ x) / lpNorm p x := by
          rw [abs_of_nonneg (inv_nonneg.mpr hx_norm_pos.le), div_eq_mul_inv, mul_comm]

/-- The values of the output ℓᵖ norm on the input ℓᵖ unit sphere form a compact set. -/
theorem isCompact_lpMatrixNormUnitSphereValues {m n : ℕ} (p : ENNReal) [Fact (1 ≤ p)]
    (A : Matrix (Fin m) (Fin n) ℝ) :
    IsCompact (lpMatrixNormUnitSphereValues p A) := by
  let T := (A.toLpLin p p).toContinuousLinearMap
  have hImage : lpMatrixNormUnitSphereValues p A =
      (fun x ↦ ‖T x‖) '' Metric.sphere (0 : WithLp p (Fin n → ℝ)) 1 := by
    ext r
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨WithLp.toLp p x, ?_, rfl⟩
      simpa only [Metric.mem_sphere, dist_zero_right, lpNorm, WithLp.toLp_ofLp] using hx
    · rintro ⟨x, hx, rfl⟩
      refine ⟨x.ofLp, ?_, rfl⟩
      simpa only [Metric.mem_sphere, dist_zero_right, lpNorm, WithLp.toLp_ofLp] using hx
  rw [hImage]
  exact (isCompact_sphere _ _).image T.continuous.norm

/-- The raw supremum definition of the induced `ℓ^p`
matrix norm is exactly the supremum of the unit-sphere value set. -/
theorem lpMatrixNorm_eq_sSup_unitSphereValues {m n : ℕ} (p : ENNReal) [Fact (1 ≤ p)]
    (A : Matrix (Fin m) (Fin n) ℝ) :
    lpMatrixNorm p A = sSup (lpMatrixNormUnitSphereValues p A) := by
  let ratioSet : Set ℝ := {r | ∃ x : Fin n → ℝ, x ≠ 0 ∧
    r = lpNorm p (A *ᵥ x) / lpNorm p x}
  have hEq : ratioSet = lpMatrixNormUnitSphereValues p A := by
    ext r
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨(lpNorm p x)⁻¹ • x, lpNorm_inv_smul_eq_one (p := p) hx, ?_⟩
      -- Normalize the nonzero witness to the unit sphere without changing the ratio value.
      exact (lpNorm_mulVec_inv_smul_eq_ratio (p := p) A hx).symm
    · rintro ⟨x, hx, rfl⟩
      have hx_ne : x ≠ 0 := by
        intro hx_zero
        have hx_norm_zero : lpNorm p x = 0 := by
          simpa [hx_zero] using IsVectorNorm.map_zero (f := lpNorm p) inferInstance
        rw [hx_norm_zero] at hx
        norm_num at hx
      -- A unit-sphere value is already one of the original ratios because the denominator is `1`.
      refine ⟨x, hx_ne, ?_⟩
      rw [hx, div_one]
  -- Replace the raw ratio set by the normalized unit-sphere value set.
  rw [lpMatrixNorm_eq_sup_ratio]
  exact congrArg sSup hEq

/-- The induced `ℓ^p` matrix norm is the greatest value of
`‖A *ᵥ x‖ₚ` on the unit `ℓ^p` sphere. -/
theorem isGreatest_lpMatrixNormUnitSphereValues {m n : ℕ} (p : ENNReal) [Fact (1 ≤ p)]
    [Nonempty (Fin n)]
    (A : Matrix (Fin m) (Fin n) ℝ) :
    IsGreatest (lpMatrixNormUnitSphereValues p A) (lpMatrixNorm p A) := by
  classical
  have hCompact : IsCompact (lpMatrixNormUnitSphereValues p A) :=
    isCompact_lpMatrixNormUnitSphereValues (p := p) A
  have hNonempty : (lpMatrixNormUnitSphereValues p A).Nonempty := by
    let i0 : Fin n := Classical.choice ‹Nonempty (Fin n)›
    let x0 : Fin n → ℝ := Pi.single i0 1
    have hx0_ne : x0 ≠ 0 := by
      intro hx0
      have hEval := congrArg (fun f => f i0) hx0
      simp [x0] at hEval
    refine ⟨lpNorm p (A *ᵥ ((lpNorm p x0)⁻¹ • x0)), ?_⟩
    -- produce a genuine unit-sphere witness before invoking compact extrema.
    exact ⟨(lpNorm p x0)⁻¹ • x0, lpNorm_inv_smul_eq_one (p := p) hx0_ne, rfl⟩
  -- Once the unit-sphere value set is compact, its supremum is attained.
  simpa [lpMatrixNorm_eq_sSup_unitSphereValues (p := p) A] using hCompact.isGreatest_sSup hNonempty

/-- A unit `ℓ^p` vector minimizing `‖A x‖ₚ` over the unit `ℓ^p` sphere. -/
def IsLpUnitSphereMinimizer {n : ℕ} (p : ENNReal) [Fact (1 ≤ p)]
    (A : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) : Prop :=
  lpNorm p x = 1 ∧
    ∀ y : Fin n → ℝ, lpNorm p y = 1 → lpNorm p (A *ᵥ x) ≤ lpNorm p (A *ᵥ y)

/-- Unfolding formula for `IsLpUnitSphereMinimizer`. -/
theorem isLpUnitSphereMinimizer_iff {n : ℕ} (p : ENNReal) [Fact (1 ≤ p)]
    (A : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    IsLpUnitSphereMinimizer p A x ↔
      lpNorm p x = 1 ∧
        ∀ y : Fin n → ℝ, lpNorm p y = 1 → lpNorm p (A *ᵥ x) ≤ lpNorm p (A *ᵥ y) := by
  -- This theorem only unfolds the predicate definition.
  rfl

/-- A unit ℓᵖ vector minimizing the output ℓᵖ norm and whose reciprocal output norm
equals the induced norm of the inverse matrix. -/
def IsLpMatrixNormInverseWitness {n : ℕ} (p : ENNReal) [Fact (1 ≤ p)]
    (A : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) : Prop :=
  IsLpUnitSphereMinimizer p A x ∧
    lpMatrixNorm p A⁻¹ = 1 / lpNorm p (A *ᵥ x)

/-- Unfolding formula for `IsLpMatrixNormInverseWitness`. -/
theorem isLpMatrixNormInverseWitness_iff {n : ℕ} (p : ENNReal) [Fact (1 ≤ p)]
    (A : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    IsLpMatrixNormInverseWitness p A x ↔
      IsLpUnitSphereMinimizer p A x ∧
        lpMatrixNorm p A⁻¹ = 1 / lpNorm p (A *ᵥ x) := by
  -- This theorem only unfolds the witness predicate.
  rfl

/-- An invertible square matrix attains a strictly positive
minimum of `‖A x‖ₚ` on the unit `ℓ^p` sphere. -/
theorem exists_isLpUnitSphereMinimizer_of_isUnit {n : ℕ} (p : ENNReal) [Fact (1 ≤ p)]
    [Nonempty (Fin n)] (A : Matrix (Fin n) (Fin n) ℝ) (hA : IsUnit A) :
    ∃ x : Fin n → ℝ, IsLpUnitSphereMinimizer p A x ∧ 0 < lpNorm p (A *ᵥ x) := by
  classical
  have hCompact : IsCompact (lpMatrixNormUnitSphereValues p A) :=
    isCompact_lpMatrixNormUnitSphereValues (p := p) A
  have hNonempty : (lpMatrixNormUnitSphereValues p A).Nonempty := by
    let i0 : Fin n := Classical.choice ‹Nonempty (Fin n)›
    let x0 : Fin n → ℝ := Pi.single i0 1
    have hx0_ne : x0 ≠ 0 := by
      intro hx0
      have hEval := congrArg (fun f => f i0) hx0
      simp [x0] at hEval
    refine ⟨lpNorm p (A *ᵥ ((lpNorm p x0)⁻¹ • x0)), ?_⟩
    -- Produce a concrete unit-sphere value before taking the compact minimum.
    exact ⟨(lpNorm p x0)⁻¹ • x0, lpNorm_inv_smul_eq_one (p := p) hx0_ne, rfl⟩
  obtain ⟨μ, hμ⟩ := hCompact.exists_isLeast hNonempty
  rcases hμ.1 with ⟨x, hx_unit, hxμ⟩
  refine ⟨x, ?_, ?_⟩
  · refine ⟨hx_unit, ?_⟩
    intro y hy_unit
    -- The least value in the compact image is exactly the minimizing unit-sphere value.
    simpa [hxμ] using hμ.2 ⟨y, hy_unit, rfl⟩
  · have hx_ne : x ≠ 0 := by
      intro hx_zero
      have hx_norm_zero : lpNorm p x = 0 := by
        simpa [hx_zero] using IsVectorNorm.map_zero (f := lpNorm p) inferInstance
      rw [hx_norm_zero] at hx_unit
      norm_num at hx_unit
    have hAx_nonzero : A *ᵥ x ≠ 0 := by
      intro hAx_zero
      have hInjective : Function.Injective A.mulVec := Matrix.mulVec_injective_iff_isUnit.2 hA
      apply hx_ne
      exact hInjective (by simpa using hAx_zero)
    have hAx_norm_ne : lpNorm p (A *ᵥ x) ≠ 0 := by
      intro hAx_norm_zero
      apply hAx_nonzero
      exact (IsVectorNorm.eq_zero_iff (f := lpNorm p) (A *ᵥ x)).1 hAx_norm_zero
    -- Invertibility rules out a zero image on a unit vector, so the minimum is strictly positive.
    exact lt_of_le_of_ne (IsVectorNorm.nonneg (f := lpNorm p) (A *ᵥ x))
      (by simpa using hAx_norm_ne.symm)

/-- For an invertible square matrix, the minimum value of
`‖A x‖ₚ` on the unit `ℓ^p` sphere has reciprocal equal to the inverse `ℓ^p` matrix norm. -/
theorem lpMatrixNorm_inv_eq_inv_min_ratio {n : ℕ} (p : ENNReal) [Fact (1 ≤ p)]
    [Nonempty (Fin n)] (A : Matrix (Fin n) (Fin n) ℝ) (hA : IsUnit A) :
    ∃ μ : ℝ, IsLeast (lpMatrixNormUnitSphereValues p A) μ ∧
      lpMatrixNorm p A⁻¹ = 1 / μ := by
  classical
  rcases exists_isLpUnitSphereMinimizer_of_isUnit (p := p) A hA with ⟨x, hxMin, hAx_pos⟩
  refine ⟨lpNorm p (A *ᵥ x), ?_, ?_⟩
  · rcases hxMin with ⟨hx_unit, hx_min⟩
    refine ⟨⟨x, hx_unit, rfl⟩, ?_⟩
    intro r hr
    rcases hr with ⟨y, hy_unit, rfl⟩
    -- The minimizer witness packages the least-value part of the source formula.
    exact hx_min y hy_unit
  · rcases hxMin with ⟨hx_unit, hx_min⟩
    have hUpper : lpMatrixNorm p A⁻¹ ≤ 1 / lpNorm p (A *ᵥ x) := by
      refine inducedMatrixNorm_le_of_mulVec_bound
        (domainNorm := lpNorm p) (codomainNorm := lpNorm p) (A := A⁻¹)
        (C := 1 / lpNorm p (A *ᵥ x)) (le_of_lt (one_div_pos.mpr hAx_pos)) ?_
      intro y
      by_cases hy : y = 0
      · -- The zero vector contributes the trivial bound.
        subst hy
        simp [Matrix.mulVec_zero, IsVectorNorm.map_zero (f := lpNorm p) inferInstance]
      · have hcancel : A *ᵥ (A⁻¹ *ᵥ y) = y := by
          -- Rewrite through an explicit unit witness so inverse cancellation is a matrix identity.
          rcases hA with ⟨u, rfl⟩
          simp [Matrix.mulVec_mulVec]
        have hInvy_ne : A⁻¹ *ᵥ y ≠ 0 := by
          intro hInvy_zero
          apply hy
          simpa [hInvy_zero] using hcancel.symm
        have hratio :
            lpNorm p (A *ᵥ x) ≤ lpNorm p y / lpNorm p (A⁻¹ *ᵥ y) := by
          -- Normalize `A⁻¹ *ᵥ y` to the unit sphere, then use minimality of `x`.
          calc
            lpNorm p (A *ᵥ x)
                ≤ lpNorm p (A *ᵥ ((lpNorm p (A⁻¹ *ᵥ y))⁻¹ • (A⁻¹ *ᵥ y))) := by
                    exact hx_min _ (lpNorm_inv_smul_eq_one (p := p) hInvy_ne)
            _ = lpNorm p (A *ᵥ (A⁻¹ *ᵥ y)) / lpNorm p (A⁻¹ *ᵥ y) := by
                  simpa using (lpNorm_mulVec_inv_smul_eq_ratio (p := p) A hInvy_ne)
            _ = lpNorm p y / lpNorm p (A⁻¹ *ᵥ y) := by rw [hcancel]
        have hInvy_norm_pos : 0 < lpNorm p (A⁻¹ *ᵥ y) := by
          have hInvy_norm_ne : lpNorm p (A⁻¹ *ᵥ y) ≠ 0 := by
            intro hInvy_norm_zero
            exact hInvy_ne ((IsVectorNorm.eq_zero_iff (f := lpNorm p) _).1 hInvy_norm_zero)
          exact lt_of_le_of_ne
            (IsVectorNorm.nonneg (f := lpNorm p) _) (by simpa using hInvy_norm_ne.symm)
        have hmul :
            lpNorm p (A *ᵥ x) * lpNorm p (A⁻¹ *ᵥ y) ≤ lpNorm p y := by
          -- Clear the positive denominator in the ratio estimate.
          exact (le_div_iff₀ hInvy_norm_pos).1 hratio
        -- Divide back by the positive minimizing value `‖A x‖ₚ`.
        calc
          lpNorm p (A⁻¹ *ᵥ y) ≤ lpNorm p y / lpNorm p (A *ᵥ x) := by
            exact (le_div_iff₀ hAx_pos).2 (by simpa [mul_comm] using hmul)
          _ = (1 / lpNorm p (A *ᵥ x)) * lpNorm p y := by
                rw [div_eq_mul_inv, one_div, mul_comm]
    have hLower : 1 / lpNorm p (A *ᵥ x) ≤ lpMatrixNorm p A⁻¹ := by
      have hbound := inducedMatrixNorm_mulVec_le
        (domainNorm := lpNorm p) (codomainNorm := lpNorm p) (A := A⁻¹) (A *ᵥ x)
      have hcancelInv : A⁻¹ *ᵥ (A *ᵥ x) = x := by
        -- The inverse matrix sends `A *ᵥ x` back to `x`.
        rcases hA with ⟨u, rfl⟩
        simp [Matrix.mulVec_mulVec]
      rw [hcancelInv, hx_unit] at hbound
      -- This is the induced-norm bound evaluated at the minimizing vector.
      exact (div_le_iff₀ hAx_pos).2 (by simpa [lpMatrixNorm, mul_comm] using hbound)
    -- Combine the two reciprocal inequalities.
    exact le_antisymm hUpper hLower

/-- The subordinate ℓᵖ matrix norm equals the continuous linear operator norm on the
coordinate ℓᵖ spaces. -/
theorem lpMatrixNorm_eq_opNorm {m n : ℕ} (p : ENNReal) [Fact (1 ≤ p)]
    (A : Matrix (Fin m) (Fin n) ℝ) :
    lpMatrixNorm p A = ‖(A.toLpLin p p).toContinuousLinearMap‖ := by
  let T := (A.toLpLin p p).toContinuousLinearMap
  refine le_antisymm ?_ (ContinuousLinearMap.opNorm_le_bound T
    (inducedMatrixNorm_nonneg (lpNorm p) (lpNorm p) A) ?_)
  · exact inducedMatrixNorm_le_of_mulVec_bound (lpNorm p) (lpNorm p) A
      (norm_nonneg T) (fun x ↦ T.le_opNorm (WithLp.toLp p x))
  · exact fun x ↦ inducedMatrixNorm_mulVec_le (lpNorm p) (lpNorm p) A x.ofLp

private theorem coe_sup_sum_nnnorm_eq_sup'_sum_abs {ι κ : Type}
    [Fintype ι] [Nonempty ι] [Fintype κ] (a : ι → κ → ℝ) :
    ((Finset.univ.sup fun i ↦ ∑ j, ‖a i j‖₊ : NNReal) : ℝ) =
      Finset.univ.sup' Finset.univ_nonempty (fun i ↦ ∑ j, |a i j|) := by
  let f : ι → NNReal := fun i ↦ ∑ j, ‖a i j‖₊
  obtain ⟨i, hi, h⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty f
  rw [Finset.sup'_eq_sup] at h
  change ((Finset.univ.sup f : NNReal) : ℝ) = _
  rw [h]
  apply le_antisymm
  · simpa only [f, NNReal.coe_sum, coe_nnnorm, Real.norm_eq_abs] using
      (Finset.le_sup' (f := fun i ↦ ∑ j, |a i j|) hi)
  · refine Finset.sup'_le _ _ fun k hk ↦ ?_
    have hle : f k ≤ f i := h ▸ Finset.le_sup hk
    simpa [f, NNReal.coe_sum, Real.norm_eq_abs] using NNReal.coe_le_coe.mpr hle

/-- For a nonempty column index, the induced ℓ¹ norm is the maximum absolute column sum. -/
theorem l1MatrixNorm_eq_max_columnSum {m n : ℕ} [Nonempty (Fin n)]
    (A : Matrix (Fin m) (Fin n) ℝ) :
    lpMatrixNorm (1 : ENNReal) A =
      Finset.univ.sup' Finset.univ_nonempty (fun j : Fin n ↦ ∑ i : Fin m, |A i j|) := by
  rw [lpMatrixNorm_eq_opNorm, induced_l1_norm_eq_max_column_sum, maxAbsColumnSum]
  exact coe_sup_sum_nnnorm_eq_sup'_sum_abs (fun j i ↦ A i j)

/-- The induced `ℓ^1` matrix norm is bounded above by the
maximum absolute column sum. -/
private theorem l1MatrixNorm_le_maxColumnSum {m n : ℕ} [Nonempty (Fin n)]
    (A : Matrix (Fin m) (Fin n) ℝ) :
    lpMatrixNorm (1 : ENNReal) A ≤
      Finset.univ.sup' Finset.univ_nonempty (fun j : Fin n ↦ ∑ i : Fin m, |A i j|) :=
  (l1MatrixNorm_eq_max_columnSum A).le

/-- A maximizing column gives a lower bound for the induced
`ℓ^1` matrix norm. -/
private theorem maxColumnSum_le_l1MatrixNorm {m n : ℕ} [Nonempty (Fin n)]
    (A : Matrix (Fin m) (Fin n) ℝ) :
    Finset.univ.sup' Finset.univ_nonempty (fun j : Fin n ↦ ∑ i : Fin m, |A i j|) ≤
      lpMatrixNorm (1 : ENNReal) A :=
  (l1MatrixNorm_eq_max_columnSum A).ge

section

open scoped Matrix.Norms.Operator

/-- Mathlib's `ℓ^∞` operator norm is the textbook maximum
row-sum formula written over `ℝ`. -/
theorem linfty_opNorm_eq_max_row_sum {m n : ℕ} [Nonempty (Fin m)]
    (A : Matrix (Fin m) (Fin n) ℝ) :
    ‖A‖ = Finset.univ.sup' Finset.univ_nonempty (fun i : Fin m ↦ ∑ j : Fin n, |A i j|) := by
  rw [Matrix.linfty_opNorm_def]
  exact coe_sup_sum_nnnorm_eq_sup'_sum_abs A

/-- The induced `ℓ^∞` matrix norm agrees with mathlib's
operator norm in `Matrix.Norms.Operator` scope. -/
theorem linftyMatrixNorm_eq_operatorNorm {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) :
    lpMatrixNorm (⊤ : ENNReal) A = ‖A‖ := by
  rw [lpMatrixNorm_eq_opNorm, Matrix.linfty_opNorm_eq_opNorm]
  let T : (Fin n → ℝ) →L[ℝ] (Fin m → ℝ) := ContinuousLinearMap.mk (A.mulVecLin)
  let E : WithLp ⊤ (Fin n → ℝ) ≃ₗᵢ[ℝ] (Fin n → ℝ) := PiLp.equivₗᵢ (fun _ ↦ ℝ)
  let F : WithLp ⊤ (Fin m → ℝ) ≃ₗᵢ[ℝ] (Fin m → ℝ) := PiLp.equivₗᵢ (fun _ ↦ ℝ)
  have hMap : (A.toLpLin ⊤ ⊤).toContinuousLinearMap =
      F.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
        (T.comp E.toContinuousLinearEquiv.toContinuousLinearMap) := by
    exact ContinuousLinearMap.ext fun _ ↦ rfl
  rw [hMap]
  exact (ContinuousLinearMap.opNorm_linearIsometryEquiv_comp F.symm _).trans
    (ContinuousLinearMap.opNorm_comp_linearIsometryEquiv T E)

/-- For a nonempty row index, the induced ℓ∞ norm is the maximum absolute row sum. -/
theorem linftyMatrixNorm_eq_max_rowSum {m n : ℕ} [Nonempty (Fin m)]
    (A : Matrix (Fin m) (Fin n) ℝ) :
    lpMatrixNorm (⊤ : ENNReal) A =
      Finset.univ.sup' Finset.univ_nonempty (fun i : Fin m ↦ ∑ j : Fin n, |A i j|) := by
  -- Rewrite the induced `ℓ^∞` norm to mathlib's operator norm, then apply the explicit row-sum
  -- bridge.
  rw [linftyMatrixNorm_eq_operatorNorm, linfty_opNorm_eq_max_row_sum]

/-- The induced `ℓ^∞` matrix norm is consistent with the `ℓ^∞` vector norm. -/
instance linftyOperatorMatrixNorm_consistent {m n : ℕ} :
    MatrixNormConsistent
      (linftyNorm : (Fin n → ℝ) → ℝ)
      (linftyNorm : (Fin m → ℝ) → ℝ)
      (lpMatrixNorm (⊤ : ENNReal) : Matrix (Fin m) (Fin n) ℝ → ℝ) := by
  -- This is the `p = ∞` specialization of the generic induced-norm consistency theorem.
  simpa [linftyNorm, lpMatrixNorm] using
    (inducedMatrixNorm_consistent
      (domainNorm := lpNorm (⊤ : ENNReal))
      (codomainNorm := lpNorm (⊤ : ENNReal)))

end

section

open scoped Matrix.Norms.L2Operator MatrixOrder

/-- A greatest real characteristic root of the Gram matrix whose square root
equals the induced ℓ² norm. -/
def IsL2MatrixNormMaxEigenvalueWitness {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (μ : ℝ) : Prop :=
  IsGreatest (Aᵀ * A).charpoly.roots.toFinset μ ∧
    lpMatrixNorm (2 : ENNReal) A = Real.sqrt μ

/-- Unfolding formula for `IsL2MatrixNormMaxEigenvalueWitness`. -/
theorem isL2MatrixNormMaxEigenvalueWitness_iff {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (μ : ℝ) :
    IsL2MatrixNormMaxEigenvalueWitness A μ ↔
      IsGreatest (Aᵀ * A).charpoly.roots.toFinset μ ∧
        lpMatrixNorm (2 : ENNReal) A = Real.sqrt μ := by
  -- This theorem only unfolds the witness predicate.
  rfl

/-- For a nonnegative antitone diagonal, the `ℓ²`
operator norm is the first diagonal entry. -/
private theorem l2OpNormDiagonalEqTopEntryOfNonnegAntitone {n : ℕ} [Nonempty (Fin n)]
    (d : Fin n → ℝ) (hdAnti : Antitone d) (hdNonneg : ∀ i, 0 ≤ d i) :
    let i0 : Fin n := ⟨0, by
      simpa using (Fintype.card_pos_iff.mpr ‹Nonempty (Fin n)› : 0 < Fintype.card (Fin n))⟩
    ‖Matrix.diagonal d‖ = d i0 := by
  let i0 : Fin n := ⟨0, by
    simpa using (Fintype.card_pos_iff.mpr ‹Nonempty (Fin n)› : 0 < Fintype.card (Fin n))⟩
  rw [Matrix.l2_opNorm_diagonal]
  apply le_antisymm
  · -- The sup norm of the diagonal entries is bounded above by the first ordered value.
    rw [pi_norm_le_iff_of_nonneg (hdNonneg i0)]
    intro i
    have hi0 : i0 ≤ i := Nat.zero_le _
    have hle : d i ≤ d i0 := hdAnti hi0
    simpa [Real.norm_eq_abs, abs_of_nonneg (hdNonneg i)] using hle
  · -- The first entry itself is bounded by the ambient sup norm.
    have hcoord : ‖d i0‖ ≤ ‖d‖ := norm_le_pi_norm d i0
    simpa [Real.norm_eq_abs, abs_of_nonneg (hdNonneg i0)] using hcoord

/-- `Aᵀ * A` has a greatest real charpoly root, and that
greatest root is exactly the `ℓ²` operator norm of `Aᵀ * A`. -/
theorem exists_greatest_root_eq_l2_opNorm_transpose_mul_self {m n : ℕ} [Nonempty (Fin n)]
    (A : Matrix (Fin m) (Fin n) ℝ) :
    ∃ μ : ℝ, IsGreatest (Aᵀ * A).charpoly.roots.toFinset μ ∧ ‖Aᵀ * A‖ = μ := by
  let B := Aᵀ * A
  have hPos : B.PosSemidef := by
    simpa only [B, conjTranspose_eq_transpose_of_trivial] using
      posSemidef_conjTranspose_mul_self A
  have hRoots : (↑B.charpoly.roots.toFinset : Set ℝ) = spectrum ℝ B := by
    rw [hPos.isHermitian.spectrum_real_eq_range_eigenvalues]
    ext r
    simp [hPos.isHermitian.roots_charpoly_eq_eigenvalues]
  refine ⟨‖B‖, ?_, rfl⟩
  rw [hRoots]
  exact isGreatest_spectrum_l2_opNorm_of_nonneg B hPos.nonneg

/-- For a real matrix with a nonempty column index, the characteristic polynomial of
its Gram matrix has a greatest real root, which is nonnegative. -/
theorem exists_greatest_root_transpose_mul_self {m n : ℕ} [Nonempty (Fin n)]
    (A : Matrix (Fin m) (Fin n) ℝ) :
    ∃ μ : ℝ, IsGreatest (Aᵀ * A).charpoly.roots.toFinset μ ∧ 0 ≤ μ := by
  obtain ⟨μ, hμ, hNorm⟩ := exists_greatest_root_eq_l2_opNorm_transpose_mul_self A
  exact ⟨μ, hμ, hNorm ▸ norm_nonneg _⟩

end

end Matrix

section

open scoped Matrix.Norms.L2Operator

/-- The induced `ℓ^2` matrix norm agrees with the spectral operator norm. -/
theorem l2MatrixNorm_eq_l2OperatorNorm {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) :
    lpMatrixNorm (2 : ENNReal) A = ‖A‖ := by
  rw [Matrix.l2_opNorm_def]
  exact Matrix.lpMatrixNorm_eq_opNorm 2 A

namespace Matrix

/-- For rectangular `A`, there is a greatest real root of
`(Aᵀ * A).charpoly` whose square root equals the induced `ℓ^2` matrix norm. -/
theorem l2MatrixNorm_eq_sqrt_maxEigenvalue_transpose_mul {m n : ℕ} [Nonempty (Fin n)]
    (A : Matrix (Fin m) (Fin n) ℝ) :
    ∃ μ : ℝ, IsGreatest (Aᵀ * A).charpoly.roots.toFinset μ ∧
      lpMatrixNorm (2 : ENNReal) A = Real.sqrt μ := by
  obtain ⟨μ, hμ_greatest, hμ_norm⟩ := exists_greatest_root_eq_l2_opNorm_transpose_mul_self A
  have hμ_nonneg : 0 ≤ μ := by
    rw [← hμ_norm]
    exact norm_nonneg _
  have hsq : ‖A‖ ^ 2 = μ := by
    calc
      ‖A‖ ^ 2 = ‖A‖ * ‖A‖ := by ring
      _ = ‖Aᵀ * A‖ := by
            simpa using (Matrix.l2_opNorm_conjTranspose_mul_self A).symm
      _ = μ := hμ_norm
  have hnorm_eq : ‖A‖ = Real.sqrt μ := by
    -- Both sides are nonnegative, so the squared identity identifies the norm with `√μ`.
    nlinarith [hsq, Real.sq_sqrt hμ_nonneg, norm_nonneg A, Real.sqrt_nonneg μ]
  refine ⟨μ, hμ_greatest, ?_⟩
  -- Finish by rewriting the induced `ℓ²` matrix norm to mathlib's spectral operator norm.
  simpa [l2MatrixNorm_eq_l2OperatorNorm] using hnorm_eq

/-- The induced `ℓ₂` matrix norm is consistent with the `ℓ₂` vector norm. -/
instance l2OperatorMatrixNorm_consistent {m n : ℕ} :
    MatrixNormConsistent
      (l2Norm : (Fin n → ℝ) → ℝ)
      (l2Norm : (Fin m → ℝ) → ℝ)
      (lpMatrixNorm (2 : ENNReal) : Matrix (Fin m) (Fin n) ℝ → ℝ) := by
  -- This is the `p = 2` specialization of the generic induced-norm consistency theorem.
  simpa [l2Norm, lpMatrixNorm] using
    (inducedMatrixNorm_consistent
      (domainNorm := lpNorm (2 : ENNReal))
      (codomainNorm := lpNorm (2 : ENNReal)))

/-- The induced `ℓ₂` matrix norm bounds `ℓ₂` matrix-vector multiplication. -/
theorem l2OperatorMatrixNorm_mulVec_le {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (x : Fin n → ℝ) :
    (l2Norm (A *ᵥ x)) ≤
      lpMatrixNorm (2 : ENNReal) A * (l2Norm (x)) := by
  -- This is the `p = 2` specialization of the generic subordinate-norm estimate.
  simpa [l2Norm, lpMatrixNorm] using
    (inducedMatrixNorm_mulVec_le
      (domainNorm := lpNorm (2 : ENNReal))
      (codomainNorm := lpNorm (2 : ENNReal))
      A x)

/-- The induced `ℓ₂` matrix norm is submultiplicative on compatible products. -/
theorem l2OperatorMatrixNorm_submultiplicative {l m n : ℕ}
    (A : Matrix (Fin l) (Fin m) ℝ) (B : Matrix (Fin m) (Fin n) ℝ) :
    lpMatrixNorm (2 : ENNReal) (A * B) ≤
      lpMatrixNorm (2 : ENNReal) A * lpMatrixNorm (2 : ENNReal) B := by
  simpa only [l2MatrixNorm_eq_l2OperatorNorm] using Matrix.l2_opNorm_mul A B

/-- The induced `ℓ₂` matrix norm is left orthogonally
invariant. -/
theorem l2OperatorMatrixNorm_isLeftOrthogonallyInvariant {m n : ℕ} :
    IsLeftOrthogonallyInvariantMatrixNorm
      (lpMatrixNorm (2 : ENNReal) : Matrix (Fin m) (Fin n) ℝ → ℝ) := by
  intro U hU A
  by_cases hm : Nonempty (Fin m)
  · -- Route correction: pass to mathlib's `ℓ₂` operator norm and use `Uᵀ * U = 1` to get
    -- the reverse inequality after the standard submultiplicative upper bound.
    rw [l2MatrixNorm_eq_l2OperatorNorm, l2MatrixNorm_eq_l2OperatorNorm]
    have hU_norm : ‖U‖ = (1 : ℝ) := CStarRing.norm_of_mem_unitary hU
    have hUtU : Uᵀ * U = (1 : Matrix (Fin m) (Fin m) ℝ) :=
      (Matrix.mem_orthogonalGroup_iff' (R := ℝ) (A := U)).1 hU
    have hUt_norm : ‖Uᵀ‖ = (1 : ℝ) := by
      calc
        ‖Uᵀ‖ = ‖U‖ := by simpa using (Matrix.l2_opNorm_conjTranspose U)
        _ = 1 := hU_norm
    apply le_antisymm
    · calc
        ‖U * A‖ ≤ ‖U‖ * ‖A‖ := Matrix.l2_opNorm_mul U A
        _ = ‖A‖ := by simp [hU_norm]
    · calc
        ‖A‖ = ‖Uᵀ * (U * A)‖ := by
          calc
            ‖A‖ = ‖(1 : Matrix (Fin m) (Fin m) ℝ) * A‖ := by simp
            _ = ‖Uᵀ * (U * A)‖ := by rw [← hUtU, Matrix.mul_assoc]
        _ ≤ ‖Uᵀ‖ * ‖U * A‖ := Matrix.l2_opNorm_mul Uᵀ (U * A)
        _ = ‖U * A‖ := by rw [hUt_norm, one_mul]
  · -- If `Fin m` is empty then every `m × n` matrix is definitionally `0`.
    have hEmpty : IsEmpty (Fin m) := not_nonempty_iff.mp hm
    have hZeroU : U = 0 := Subsingleton.elim _ _
    have hZeroA : A = 0 := Subsingleton.elim _ _
    subst hZeroU
    subst hZeroA
    simp

end Matrix

end
