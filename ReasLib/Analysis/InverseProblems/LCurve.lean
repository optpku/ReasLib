/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Integration reference: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Filter.Extr
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import ReasLib.Analysis.SpecialFunctions.Logarithm
import ReasLib.Analysis.SpecialFunctions.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# L-curve curvature

The L-curve uses logarithmic residual and solution energies. This module gives its
signed curvature in terms of derivatives of the logarithmic coordinates and in terms
of the energies and the solution-energy derivative. The two formulas agree under
positivity, twice continuous differentiability, and the stated relations linking the
first and second derivatives of the two energies.

The energy formula splits into two normalized terms with a common denominator.
The corner criterion compares the signed curvature against all positive parameters.

## References

* Curtis R. Vogel, *Computational Methods for Inverse Problems* (2002), Chapter 7.
-/

public section

noncomputable section

namespace LCurve

/-- The logarithmic coordinate `α ↦ log (E α)` of an L-curve energy function `E`. -/
@[expose] def logEnergy (E : ℝ → ℝ) : ℝ → ℝ :=
  fun α ↦ Real.log (E α)

/-- The logarithmic energy coordinate at `α` is the real logarithm of the energy at `α`. -/
theorem logEnergy_apply (E : ℝ → ℝ) (α : ℝ) :
    logEnergy E α = Real.log (E α) := rfl

/-- The signed curvature expression `(X'' Y' - X' Y'') / (X'^2 + Y'^2)^(3/2)`
on the supplied logarithmic coordinates `X` and `Y`. -/
@[expose] def curvatureOfLogs (X Y : ℝ → ℝ) : ℝ → ℝ :=
  fun α ↦
    (iteratedDeriv 2 X α * deriv Y α - deriv X α * iteratedDeriv 2 Y α) /
      Real.rpow (deriv X α ^ 2 + deriv Y α ^ 2) (3 / 2 : ℝ)

/-- The pointwise signed curvature formula in terms of the first and second derivatives of the
logarithmic coordinates. -/
theorem curvatureOfLogs_def (X Y : ℝ → ℝ) (α : ℝ) :
    curvatureOfLogs X Y α =
      (iteratedDeriv 2 X α * deriv Y α - deriv X α * iteratedDeriv 2 Y α) /
        Real.rpow (deriv X α ^ 2 + deriv Y α ^ 2) (3 / 2 : ℝ) := by
  simp [curvatureOfLogs]

/-- The L-curve curvature expression in terms of the parameter, the residual energy `R`,
the solution energy `S`, and the first derivative of `S`. -/
@[expose] def curvatureFromEnergies (R S : ℝ → ℝ) : ℝ → ℝ :=
  fun α ↦
    -(R α * S α * (α * R α + α ^ 2 * S α) + (R α * S α) ^ 2 / deriv S α) /
      Real.rpow (R α ^ 2 + α ^ 2 * S α ^ 2) (3 / 2 : ℝ)

/-- The pointwise energy formula for L-curve curvature at `α` in terms of `R α`, `S α`,
and `deriv S α`. -/
theorem curvatureFromEnergies_def (R S : ℝ → ℝ) (α : ℝ) :
    curvatureFromEnergies R S α =
      -(R α * S α * (α * R α + α ^ 2 * S α) + (R α * S α) ^ 2 / deriv S α) /
        Real.rpow (R α ^ 2 + α ^ 2 * S α ^ 2) (3 / 2 : ℝ) := by
  simp [curvatureFromEnergies]

/-- The normalized L-curve curvature term from the residual and solution energies
`R` and `S` at `α`, with no energy derivative in the numerator. -/
@[expose] def leadingEnergyCurvatureTerm (R S : ℝ → ℝ) (α : ℝ) : ℝ :=
  R α * S α * (α * R α + α ^ 2 * S α) /
    Real.rpow (R α ^ 2 + α ^ 2 * S α ^ 2) (3 / 2 : ℝ)

/-- The leading curvature term at `α` is the energy numerator divided by the
common L-curve curvature denominator. -/
theorem leadingEnergyCurvatureTerm_apply (R S : ℝ → ℝ) (α : ℝ) :
    leadingEnergyCurvatureTerm R S α =
      R α * S α * (α * R α + α ^ 2 * S α) /
        Real.rpow (R α ^ 2 + α ^ 2 * S α ^ 2) (3 / 2 : ℝ) := rfl

/-- The normalized L-curve curvature term formed from the squared product of
`R α` and `S α` divided by the solution energy derivative at `α` and the
common curvature denominator. -/
@[expose] def derivativeEnergyCurvatureTerm (R S : ℝ → ℝ) (α : ℝ) : ℝ :=
  ((R α * S α) ^ 2 / deriv S α) /
    Real.rpow (R α ^ 2 + α ^ 2 * S α ^ 2) (3 / 2 : ℝ)

/-- The derivative-dependent curvature term at `α` divides the squared energy
product by `deriv S α` and then by the common curvature denominator. -/
theorem derivativeEnergyCurvatureTerm_apply (R S : ℝ → ℝ) (α : ℝ) :
    derivativeEnergyCurvatureTerm R S α =
      ((R α * S α) ^ 2 / deriv S α) /
        Real.rpow (R α ^ 2 + α ^ 2 * S α ^ 2) (3 / 2 : ℝ) := rfl

/-- For positive residual energy `R`, the curvature denominator
`(R ^ 2 + α ^ 2 * S ^ 2) ^ (3 / 2)` factors through the normalized ratio
`u = α * S / R` as `R ^ 3 * (1 + u ^ 2) ^ (3 / 2)`. -/
lemma curvatureDenominator_factor {R S a : ℝ} (hR : 0 < R) :
    Real.rpow (R ^ 2 + a ^ 2 * S ^ 2) (3 / 2 : ℝ) =
      R ^ 3 * Real.rpow (1 + (a * S / R) ^ 2) (3 / 2 : ℝ) := by
  show (R ^ 2 + a ^ 2 * S ^ 2) ^ (3 / 2 : ℝ) =
      R ^ 3 * (1 + (a * S / R) ^ 2) ^ (3 / 2 : ℝ)
  have hfac : R ^ 2 + a ^ 2 * S ^ 2 = R ^ 2 * (1 + (a * S / R) ^ 2) := by
    field_simp [hR.ne']
  rw [hfac,
    Real.mul_rpow (x := R ^ 2) (y := 1 + (a * S / R) ^ 2) (z := (3 / 2 : ℝ))
      (by positivity) (by positivity)]
  rw [show (R ^ 2) ^ (3 / 2 : ℝ) = R ^ 3 from Real.rpow_sq_three_halves_of_pos hR]

/-- For positive residual energy `R`, the leading normalized curvature term
is the scalar profile of `u = a * S / R`. -/
lemma leadingCurvature_eq_profile {R S a : ℝ} (hR : 0 < R) :
    R * S * (a * R + a ^ 2 * S) / Real.rpow (R ^ 2 + a ^ 2 * S ^ 2) (3 / 2 : ℝ) =
      (a * S / R) * (1 + a * S / R) / Real.rpow (1 + (a * S / R) ^ 2) (3 / 2 : ℝ) := by
  have hnum : R * S * (a * R + a ^ 2 * S) = R ^ 3 * ((a * S / R) * (1 + a * S / R)) := by
    field_simp [hR.ne']
  rw [hnum, curvatureDenominator_factor hR]
  have hR3 : (R : ℝ) ^ 3 ≠ 0 := pow_ne_zero 3 hR.ne'
  field_simp

/-- For positive residual energy `R` and signed solution-energy derivative `d`,
the derivative-dependent normalized curvature term has numerator
`z = S ^ 2 / (R * d)` over the denominator `(1 + (a * S / R) ^ 2) ^ (3 / 2)`. -/
lemma derivativeCurvature_eq_profile {R S d a : ℝ} (hR : 0 < R) :
    ((R * S) ^ 2 / d) / Real.rpow (R ^ 2 + a ^ 2 * S ^ 2) (3 / 2 : ℝ) =
      (S ^ 2 / (R * d)) / Real.rpow (1 + (a * S / R) ^ 2) (3 / 2 : ℝ) := by
  rw [curvatureDenominator_factor hR]
  by_cases hd : d = 0
  · rw [hd]
    simp
  · have hR3 : (R : ℝ) ^ 3 ≠ 0 := pow_ne_zero 3 hR.ne'
    field_simp

/-- If the scalar ratios `u` and `z` tend to zero, the derivative-dependent
curvature profile tends to zero because its denominator tends to one. -/
theorem derivativeCurvatureProfile_tendsto_zero {u z : ℕ → ℝ}
    (hu : Filter.Tendsto u Filter.atTop (nhds (0 : ℝ)))
    (hz : Filter.Tendsto z Filter.atTop (nhds (0 : ℝ))) :
    Filter.Tendsto
      (fun n ↦ z n / Real.rpow (1 + u n ^ 2) (3 / 2 : ℝ))
      Filter.atTop (nhds (0 : ℝ)) := by
  have h_base :
      Filter.Tendsto (fun n ↦ 1 + u n ^ 2) Filter.atTop (nhds (1 : ℝ)) := by
    simpa [pow_two] using tendsto_const_nhds.add (hu.mul hu)
  have h_den :
      Filter.Tendsto (fun n ↦ Real.rpow (1 + u n ^ 2) (3 / 2 : ℝ))
        Filter.atTop (nhds (1 : ℝ)) := by
    simpa using h_base.rpow_const (Or.inl one_ne_zero)
  change Filter.Tendsto (z / fun n ↦ Real.rpow (1 + u n ^ 2) (3 / 2 : ℝ))
    Filter.atTop (nhds (0 : ℝ))
  simpa only [zero_div] using hz.div h_den one_ne_zero

/-- The leading scalar curvature profile tends to zero when its normalized
ratio `u` tends to zero, since the numerator `u · (1 + u)` tends to zero. -/
theorem leadingCurvatureProfile_tendsto_zero {u : ℕ → ℝ}
    (hu : Filter.Tendsto u Filter.atTop (nhds (0 : ℝ))) :
    Filter.Tendsto
      (fun n ↦ u n * (1 + u n) / Real.rpow (1 + u n ^ 2) (3 / 2 : ℝ))
      Filter.atTop (nhds (0 : ℝ)) := by
  have h_one_add : Filter.Tendsto (fun n ↦ 1 + u n) Filter.atTop (nhds (1 : ℝ)) := by
    simpa using tendsto_const_nhds.add hu
  have h_num :
      Filter.Tendsto (fun n ↦ u n * (1 + u n)) Filter.atTop (nhds (0 : ℝ)) := by
    simpa using hu.mul h_one_add
  exact derivativeCurvatureProfile_tendsto_zero hu h_num

/-- The signed energy curvature at `α` is the negative of the sum of the
leading and derivative-dependent normalized terms. -/
theorem curvatureFromEnergies_eq_neg_add (R S : ℝ → ℝ) (α : ℝ) :
    curvatureFromEnergies R S α =
      -(leadingEnergyCurvatureTerm R S α + derivativeEnergyCurvatureTerm R S α) := by
  rw [curvatureFromEnergies_def, leadingEnergyCurvatureTerm_apply,
    derivativeEnergyCurvatureTerm_apply, neg_div, add_div]

/-- A parameter `α` satisfies the corner criterion if its curvature is at least that of every
positive parameter. -/
@[expose] def IsCornerParameter (κ : ℝ → ℝ) (α : ℝ) : Prop :=
  IsMaxOn κ (Set.Ioi (0 : ℝ)) α

/-- The corner criterion at `α` is equivalent to the curvature at `α` being maximal among
the curvature values at positive parameters. -/
theorem IsCornerParameter_iff (κ : ℝ → ℝ) (α : ℝ) :
    IsCornerParameter κ α ↔ IsMaxOn κ (Set.Ioi (0 : ℝ)) α := Iff.rfl

/-- For real energies `R` and `S` that are positive and twice continuously differentiable at
`α`, the signed curvature of their logarithmic coordinates equals the energy formula if
`S' > 0`, `R' = -α S'`, and `R'' = -(S' + α S'')` at `α`. -/
theorem curvatureOfLogs_eq_curvatureFromEnergies_of_solutionDeriv_pos
    (R S : ℝ → ℝ) (α : ℝ)
    (hR_smooth : ContDiffAt ℝ 2 R α) (hS_smooth : ContDiffAt ℝ 2 S α)
    (hR_pos : 0 < R α) (hS_pos : 0 < S α) (hS'_pos : 0 < deriv S α)
    (hR' : deriv R α = -α * deriv S α)
    (hR'' : iteratedDeriv 2 R α = -(deriv S α + α * iteratedDeriv 2 S α)) :
    curvatureOfLogs (logEnergy R) (logEnergy S) α = curvatureFromEnergies R S α := by
  have hR_diff : DifferentiableAt ℝ R α := hR_smooth.differentiableAt (by norm_num)
  have hS_diff : DifferentiableAt ℝ S α := hS_smooth.differentiableAt (by norm_num)
  have hX' : deriv (logEnergy R) α = deriv R α / R α :=
    deriv.log hR_diff hR_pos.ne'
  have hY' : deriv (logEnergy S) α = deriv S α / S α :=
    deriv.log hS_diff hS_pos.ne'
  have hX'' :
      iteratedDeriv 2 (logEnergy R) α =
        iteratedDeriv 2 R α / R α - (deriv R α) ^ 2 / (R α) ^ 2 :=
    Real.iteratedDeriv_two_log_comp_of_pos hR_smooth hR_pos
  have hY'' :
      iteratedDeriv 2 (logEnergy S) α =
        iteratedDeriv 2 S α / S α - (deriv S α) ^ 2 / (S α) ^ 2 :=
    Real.iteratedDeriv_two_log_comp_of_pos hS_smooth hS_pos
  have hCurvatureNumerator :
      iteratedDeriv 2 (logEnergy R) α * deriv (logEnergy S) α -
          deriv (logEnergy R) α * iteratedDeriv 2 (logEnergy S) α
        =
          -((deriv S α) ^ 2 *
              (R α * S α + α * R α * deriv S α + α ^ 2 * S α * deriv S α)) /
            (R α ^ 2 * S α ^ 2) := by
    -- Substitute the log-derivative identities and cancel the `S''` terms algebraically.
    rw [hX'', hY', hX', hY'', hR', hR'']
    field_simp [hR_pos.ne', hS_pos.ne']
    ring
  have hEnergyDenArg_pos : 0 < R α ^ 2 + α ^ 2 * S α ^ 2 := by
    have hR_sq_pos : 0 < R α ^ 2 := by
      positivity
    have hTail_nonneg : 0 ≤ α ^ 2 * S α ^ 2 := by
      positivity
    linarith
  have hCurvatureDenominator :
      Real.rpow
          (deriv (logEnergy R) α ^ 2 +
            deriv (logEnergy S) α ^ 2)
          (3 / 2 : ℝ)
        =
          (deriv S α) ^ 3 *
              Real.rpow (R α ^ 2 + α ^ 2 * S α ^ 2) (3 / 2 : ℝ) /
            (R α ^ 3 * S α ^ 3) := by
    -- Normalize the denominator to the squared energy terms.
    rw [hX', hY', hR']
    calc
      Real.rpow (((-α * deriv S α) / R α) ^ 2 + (deriv S α / S α) ^ 2) (3 / 2 : ℝ)
          =
            Real.rpow
              (((deriv S α) ^ 2 * (R α ^ 2 + α ^ 2 * S α ^ 2)) / (R α ^ 2 * S α ^ 2))
              (3 / 2 : ℝ) := by
                congr 1
                field_simp [hR_pos.ne', hS_pos.ne']
                ring
      _ =
            Real.rpow ((deriv S α) ^ 2 * (R α ^ 2 + α ^ 2 * S α ^ 2)) (3 / 2 : ℝ) /
              Real.rpow (R α ^ 2 * S α ^ 2) (3 / 2 : ℝ) := by
                simpa using
                  (Real.div_rpow
                    (x := (deriv S α) ^ 2 * (R α ^ 2 + α ^ 2 * S α ^ 2))
                    (y := R α ^ 2 * S α ^ 2)
                    (by positivity) (by positivity) (3 / 2 : ℝ))
      _ =
            (Real.rpow ((deriv S α) ^ 2) (3 / 2 : ℝ) *
                Real.rpow (R α ^ 2 + α ^ 2 * S α ^ 2) (3 / 2 : ℝ)) /
              (Real.rpow (R α ^ 2) (3 / 2 : ℝ) * Real.rpow (S α ^ 2) (3 / 2 : ℝ)) := by
                rw [show
                    Real.rpow ((deriv S α) ^ 2 * (R α ^ 2 + α ^ 2 * S α ^ 2)) (3 / 2 : ℝ) =
                      Real.rpow ((deriv S α) ^ 2) (3 / 2 : ℝ) *
                        Real.rpow (R α ^ 2 + α ^ 2 * S α ^ 2) (3 / 2 : ℝ) by
                      simpa using
                        (Real.mul_rpow
                          (x := (deriv S α) ^ 2)
                          (y := R α ^ 2 + α ^ 2 * S α ^ 2)
                          (z := (3 / 2 : ℝ))
                          (by positivity) (le_of_lt hEnergyDenArg_pos)),
                  show
                    Real.rpow (R α ^ 2 * S α ^ 2) (3 / 2 : ℝ) =
                      Real.rpow (R α ^ 2) (3 / 2 : ℝ) *
                        Real.rpow (S α ^ 2) (3 / 2 : ℝ) by
                      simpa using
                        (Real.mul_rpow
                          (x := R α ^ 2)
                          (y := S α ^ 2)
                          (z := (3 / 2 : ℝ))
                          (by positivity) (by positivity))]
      _ =
            (deriv S α) ^ 3 * Real.rpow (R α ^ 2 + α ^ 2 * S α ^ 2) (3 / 2 : ℝ) /
              (R α ^ 3 * S α ^ 3) := by
                rw [Real.rpow_sq_three_halves_of_pos hS'_pos,
                  Real.rpow_sq_three_halves_of_pos hR_pos,
                  Real.rpow_sq_three_halves_of_pos hS_pos]
  have hEnergyRpow_pos :
      0 < Real.rpow (R α ^ 2 + α ^ 2 * S α ^ 2) (3 / 2 : ℝ) := by
    exact Real.rpow_pos_of_pos hEnergyDenArg_pos _
  rw [curvatureOfLogs_def, hCurvatureNumerator, hCurvatureDenominator, curvatureFromEnergies_def]
  field_simp [hR_pos.ne', hS_pos.ne', hS'_pos.ne', hEnergyRpow_pos.ne']
  ring

end LCurve
