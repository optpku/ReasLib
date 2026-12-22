/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.MeasureTheory.Measure.UnitInterval
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
import ReasLib.Analysis.OneVariable.RiemannSum
public import ReasLib.Probability.EmpiricalDistribution

/-!
# Riemann sums as measures on the unit interval

The uniform empirical probability measure on the mesh `k / (n + 1)` includes
both endpoints. Rescaling it to give each point weight `1 / (n + 1)` yields a
finite measure whose integrals against bounded continuous functions are
endpoint-inclusive Riemann sums. These finite measures converge weakly to
Lebesgue measure restricted to the unit interval.
-/

public section

open Filter
open scoped BigOperators Topology NNReal ENNReal

noncomputable section

namespace MeasureTheory

/-- The finite measure obtained by restricting Lebesgue measure to the unit interval. -/
@[expose] def FiniteMeasure.unitIntervalVolume : FiniteMeasure ℝ :=
  ⟨volumeUnitInterval, inferInstance⟩

/-- The uniform empirical probability measure on the mesh
`{k / (n + 1) | 0 ≤ k ≤ n + 1}`, with weight `1 / (n + 2)` at each point. -/
@[expose] def ProbabilityMeasure.unitIntervalGrid (n : ℕ) : ProbabilityMeasure ℝ :=
  empiricalDistributionTuple (fun k : Fin (Nat.succPNat (n + 1)) ↦ (k : ℝ) / (n + 1 : ℝ))

/-- The finite quadrature measure on the uniform mesh `{k / (n + 1) | 0 ≤ k ≤ n + 1}`.
It scales the uniform empirical probability measure to give each point weight `1 / (n + 1)`. -/
@[expose] def FiniteMeasure.unitIntervalDiracRiemann (n : ℕ) : FiniteMeasure ℝ :=
  ((n + 2 : ℝ≥0) / (n + 1 : ℝ≥0)) • (ProbabilityMeasure.unitIntervalGrid n).toFiniteMeasure

/-- Integrating a bounded continuous real-valued function against the finite quadrature measure
gives the Riemann sum including both endpoints, with weight `1 / (n + 1)` at each point. -/
lemma FiniteMeasure.integral_unitIntervalDiracRiemann_eq_sum (f : BoundedContinuousFunction ℝ ℝ) (n : ℕ) :
    ∫ x, f x ∂(FiniteMeasure.unitIntervalDiracRiemann n : Measure ℝ) =
      (1 / (n + 1 : ℝ)) * ∑ k : Fin (n + 2), f ((k : ℝ) / (n + 1 : ℝ)) := by
  -- Route correction: unfold the finite measure directly instead of relying on a fragile
  -- definitional `change` through the coercion `FiniteMeasure ℝ → Measure ℝ`.
  rw [FiniteMeasure.unitIntervalDiracRiemann]
  rw [FiniteMeasure.toMeasure_smul]
  have hsmulMeasure :
      (((n + 2 : ℝ≥0) / (n + 1 : ℝ≥0)) •
          ((ProbabilityMeasure.unitIntervalGrid n).toFiniteMeasure : Measure ℝ)) =
        ((((n + 2 : ℝ≥0) / (n + 1 : ℝ≥0) : ℝ≥0∞) •
          ((ProbabilityMeasure.unitIntervalGrid n).toFiniteMeasure : Measure ℝ))) := by
    ext s hs
    simp [smul_eq_mul]
  rw [hsmulMeasure]
  rw [integral_smul_measure]
  rw [ProbabilityMeasure.unitIntervalGrid]
  rw [ProbabilityMeasure.toMeasure_comp_toFiniteMeasure_eq_toMeasure]
  rw [empiricalDistributionTuple, empiricalDistribution_toMeasure]
  rw [integral_smul_measure]
  rw [integral_finsetSum_measure]
  · simp only [integral_dirac, smul_eq_mul]
    have hcoeff :
        (((((n + 2 : ℝ≥0) / (n + 1 : ℝ≥0)) : ℝ≥0∞).toReal) *
            ((((Nat.succPNat (n + 1) : ℕ+) : ℝ≥0∞)⁻¹).toReal)) =
          (1 / (n + 1 : ℝ)) := by
      have hTwo : (n + 2 : ℝ) ≠ 0 := by positivity
      have hOne : (n + 1 : ℝ) ≠ 0 := by positivity
      have hnum :
          ((((n + 2 : ℝ≥0) / (n + 1 : ℝ≥0)) : ℝ≥0∞).toReal) =
            ((n + 2 : ℝ) / (n + 1 : ℝ)) := by
        rw [ENNReal.toReal_div]
        rfl
      have hcard :
          (((Nat.succPNat (n + 1) : ℕ+) : ℝ≥0∞)) = (n + 2 : ℝ≥0∞) := by
        have hcardNat : (((Nat.succPNat (n + 1) : ℕ+) : ℕ)) = n + 2 := by
          simp [Nat.succPNat_coe, Nat.succ_eq_add_one, add_assoc]
        exact_mod_cast hcardNat
      have hden :
          ((((Nat.succPNat (n + 1) : ℕ+) : ℝ≥0∞)⁻¹).toReal) = ((n + 2 : ℝ)⁻¹) := by
        rw [hcard, ENNReal.toReal_inv]
        rfl
      -- Proof comment: convert the NNReal/ENNReal coefficients to real numbers first, then close
      -- the remaining scalar identity in `ℝ`.
      calc
        (((((n + 2 : ℝ≥0) / (n + 1 : ℝ≥0)) : ℝ≥0∞).toReal) *
            ((((Nat.succPNat (n + 1) : ℕ+) : ℝ≥0∞)⁻¹).toReal))
            = (((n + 2 : ℝ) / (n + 1 : ℝ)) * ((n + 2 : ℝ)⁻¹)) := by
                rw [hnum, hden]
        _ = (1 / (n + 1 : ℝ)) := by
          field_simp [hTwo, hOne]
    rw [← mul_assoc, hcoeff]
    rfl
  · intro k hk
    exact f.integrable _

/-- The finite measures on the closed unit grid with weight `1 / (n + 1)` per point converge
weakly to Lebesgue measure restricted to `[0, 1]`. The shift by one makes the mesh width
well-defined for every natural index. -/
theorem FiniteMeasure.tendsto_unitIntervalDiracRiemann :
    Tendsto FiniteMeasure.unitIntervalDiracRiemann atTop (𝓝 FiniteMeasure.unitIntervalVolume) := by
  rw [FiniteMeasure.tendsto_iff_forall_integral_tendsto]
  intro f
  -- Proof comment: weak convergence of finite measures is equivalent to convergence of all bounded
  -- continuous real-valued test integrals, and the previous helpers identify those integrals with
  -- the closed-grid Riemann sums.
  simpa [FiniteMeasure.integral_unitIntervalDiracRiemann_eq_sum, FiniteMeasure.unitIntervalVolume,
    volumeUnitInterval] using
    ReasLib.OneVariable.tendsto_unitIntervalClosedGridRiemannSum f

end MeasureTheory

end
