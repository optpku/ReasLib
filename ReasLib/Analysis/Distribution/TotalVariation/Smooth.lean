/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, ReasBook, Yifan Bai, Wanli Ma, Zichen Wang
Integration reference: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Sobolev.W11.Smooth
public import ReasLib.Analysis.Distribution.TotalVariation.Sobolev

/-!
# Total variation of compactly supported C¹ scalars

On an open Euclidean domain, the real total variation of the L¹ class of a C¹ scalar
supported compactly inside the domain is the integral of its Fréchet derivative norm.
-/

public section

open scoped ContDiff

namespace VariationalRegularization

variable {d : ℕ}

/-- The real total variation of the L¹ class of a C¹ scalar whose compact support lies inside
`Ω` equals the integral over `Ω` of the norm of its ambient Fréchet derivative. -/
theorem totalVariation_toReal_eq_integral_norm_fderiv
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ_smooth : ContDiff ℝ 1 φ)
    (hφ_compact : HasCompactSupport φ)
    (hφ_subset : tsupport φ ⊆ (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    (totalVariation
        (MeasureTheory.MemLp.toLp φ
          (hφ_smooth.continuous.memLp_of_hasCompactSupport
            (μ := domainMeasure Ω) hφ_compact))).toReal =
      ∫ x, ‖fderiv ℝ φ x‖ ∂domainMeasure Ω := by
  -- Apply the weak-gradient formula for total variation to the Sobolev realization.
  rcases
      W11.exists_of_contDiff_hasCompactSupport
        (Ω := Ω) (φ := φ) hφ_smooth hφ_compact hφ_subset with
    ⟨w, hw_toL1, hw_grad⟩
  calc
    (totalVariation
        (MeasureTheory.MemLp.toLp φ
          (hφ_smooth.continuous.memLp_of_hasCompactSupport
            (μ := domainMeasure Ω) hφ_compact))).toReal
        = (totalVariation w.toL1).toReal := by
            rw [hw_toL1]
    _ = ∫ x, ‖w.weakGradient x‖ ∂domainMeasure Ω := by
          exact W11.totalVariation_toReal_eq_integral_norm w
    _ = ∫ x, ‖fderiv ℝ φ x‖ ∂domainMeasure Ω := hw_grad

/-- An upper bound on the real total variation of a compactly supported C¹ scalar in `Ω`
also bounds its Fréchet derivative norm integral on `Ω`. -/
theorem integral_norm_fderiv_le_of_totalVariation_toReal_le
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    {B : ℝ}
    (hφ_smooth : ContDiff ℝ 1 φ)
    (hφ_compact : HasCompactSupport φ)
    (hφ_subset : tsupport φ ⊆ (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hTV :
      (totalVariation
          (MeasureTheory.MemLp.toLp φ
            (hφ_smooth.continuous.memLp_of_hasCompactSupport
              (μ := domainMeasure Ω) hφ_compact))).toReal ≤ B) :
    ∫ x, ‖fderiv ℝ φ x‖ ∂domainMeasure Ω ≤ B := by
  rw [← totalVariation_toReal_eq_integral_norm_fderiv
    (Ω := Ω) (φ := φ) hφ_smooth hφ_compact hφ_subset]
  exact hTV

end VariationalRegularization
