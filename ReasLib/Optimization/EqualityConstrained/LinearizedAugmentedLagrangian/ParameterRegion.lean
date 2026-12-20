/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.EqualityConstrained.LinearizedAugmentedLagrangian.CorrectionParameters

/-!
# Parameter regions for base and corrected LALM

Fixing the proximal and penalty parameters leaves the positive step
radius and multiplier bound as the coordinates of each admissibility
region. The initialized regions also impose the bounds on the initial
multiplier and scaled constraint residual.

With at least one constraint, the base region is contained in the
corrected region at the same parameter values. The inclusion also holds
for the initialized regions when the starting data are shared.
-/

public section

open scoped NNReal

namespace LALM

variable {n m : ℕ}
variable {f : EuclideanSpace ℝ (Fin n) → ℝ}
variable {c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}

/-- The base sufficient-parameter region at fixed `β` and `ρ`.

Its varying coordinates are the positive step radius `Δ` and multiplier bound `Λ`,
and membership means that the four initialization-independent NR-LALM
admissibility inequalities hold. -/
@[expose] def parameterRegion (h : EqualityConstrained.Regularity f c)
    (beta rho : NNRealˣ) : Set (NNRealˣ × NNRealˣ) :=
  {values | ∃ params : _root_.LALM.AdmissibleParameters h,
    params.beta = beta ∧ params.rho = rho ∧
      params.delta = values.1 ∧ params.multiplierBound = values.2}

/-- Membership in the base parameter region exposes its admissible parameter
certificate and fixed coordinates. -/
theorem mem_parameterRegion
    (h : EqualityConstrained.Regularity f c)
    (beta rho : NNRealˣ) (values : NNRealˣ × NNRealˣ) :
    values ∈ parameterRegion h beta rho ↔
      ∃ params : _root_.LALM.AdmissibleParameters h,
        params.beta = beta ∧ params.rho = rho ∧
          params.delta = values.1 ∧ params.multiplierBound = values.2 := Iff.rfl

/-- The NR-LALM sufficient-parameter region at fixed proximal and penalty
parameters and fixed initialization. -/
@[expose] def initializedParameterRegion (h : EqualityConstrained.Regularity f c)
    (beta rho : NNRealˣ) (x₀ : EuclideanSpace ℝ (Fin n))
    (multiplier₀ : EuclideanSpace ℝ (Fin m)) : Set (NNRealˣ × NNRealˣ) :=
  {values | ∃ params : _root_.LALM.Parameters h x₀ multiplier₀,
    params.beta = beta ∧ params.rho = rho ∧
      params.delta = values.1 ∧ params.multiplierBound = values.2}

/-- Membership in the initialized NR-LALM parameter region exposes one
certificate with the prescribed common data. -/
theorem mem_initializedParameterRegion
    (h : EqualityConstrained.Regularity f c)
    (beta rho : NNRealˣ) (x₀ : EuclideanSpace ℝ (Fin n))
    (multiplier₀ : EuclideanSpace ℝ (Fin m))
    (values : NNRealˣ × NNRealˣ) :
    values ∈ initializedParameterRegion h beta rho x₀ multiplier₀ ↔
      ∃ params : _root_.LALM.Parameters h x₀ multiplier₀,
        params.beta = beta ∧ params.rho = rho ∧
          params.delta = values.1 ∧ params.multiplierBound = values.2 := Iff.rfl

/-- Forgetting the initialization bounds maps the initialized NR-LALM region
into its auxiliary parameter region. -/
theorem initializedParameterRegion_subset_parameterRegion
    (h : EqualityConstrained.Regularity f c)
    (beta rho : NNRealˣ) (x₀ : EuclideanSpace ℝ (Fin n))
    (multiplier₀ : EuclideanSpace ℝ (Fin m)) :
    initializedParameterRegion h beta rho x₀ multiplier₀ ⊆
      parameterRegion h beta rho := by
  intro values hvalues
  rw [mem_initializedParameterRegion] at hvalues
  obtain ⟨params, hbeta, hrho, hdelta, hmultiplierBound⟩ := hvalues
  rw [mem_parameterRegion]
  exact ⟨params.toAdmissibleParameters, hbeta, hrho, hdelta,
    hmultiplierBound⟩

namespace Correction

/-- The corrected sufficient-parameter region at fixed `β` and `ρ`.

Its varying coordinates are the positive step radius `Δ` and multiplier bound `Λ`,
and membership means that the four corrected initialization-independent inequalities
hold. -/
@[expose] def parameterRegion (h : EqualityConstrained.Regularity f c)
    (beta rho : NNRealˣ) : Set (NNRealˣ × NNRealˣ) :=
  {values | ∃ params : AdmissibleParameters h,
    params.beta = beta ∧ params.rho = rho ∧
      params.delta = values.1 ∧ params.multiplierBound = values.2}

/-- Membership in the corrected parameter region exposes its admissible parameter
certificate and fixed coordinates. -/
theorem mem_parameterRegion
    (h : EqualityConstrained.Regularity f c)
    (beta rho : NNRealˣ) (values : NNRealˣ × NNRealˣ) :
    values ∈ parameterRegion h beta rho ↔
      ∃ params : AdmissibleParameters h,
        params.beta = beta ∧ params.rho = rho ∧
          params.delta = values.1 ∧ params.multiplierBound = values.2 := Iff.rfl

/-- The NR-LALM+SOC sufficient-parameter region at fixed proximal and penalty
parameters and fixed initialization. -/
@[expose] def initializedParameterRegion (h : EqualityConstrained.Regularity f c)
    (beta rho : NNRealˣ) (x₀ : EuclideanSpace ℝ (Fin n))
    (multiplier₀ : EuclideanSpace ℝ (Fin m)) : Set (NNRealˣ × NNRealˣ) :=
  {values | ∃ params : Parameters h x₀ multiplier₀,
    params.beta = beta ∧ params.rho = rho ∧
      params.delta = values.1 ∧ params.multiplierBound = values.2}

/-- Membership in the initialized NR-LALM+SOC parameter region exposes one
certificate with the prescribed common data. -/
theorem mem_initializedParameterRegion
    (h : EqualityConstrained.Regularity f c)
    (beta rho : NNRealˣ) (x₀ : EuclideanSpace ℝ (Fin n))
    (multiplier₀ : EuclideanSpace ℝ (Fin m))
    (values : NNRealˣ × NNRealˣ) :
    values ∈ initializedParameterRegion h beta rho x₀ multiplier₀ ↔
      ∃ params : Parameters h x₀ multiplier₀,
        params.beta = beta ∧ params.rho = rho ∧
          params.delta = values.1 ∧ params.multiplierBound = values.2 := Iff.rfl

/-- For at least one constraint, the four NR-LALM inequalities imply the
NR-LALM+SOC inequalities for the same tuple. -/
theorem parameterRegion_mono (h : EqualityConstrained.Regularity f c)
    (hm : 0 < m) (beta rho : NNRealˣ) :
    LALM.parameterRegion h beta rho ⊆ parameterRegion h beta rho := by
  intro values hvalues
  rw [LALM.mem_parameterRegion] at hvalues
  obtain ⟨base, hbeta, hrho, hdelta, hmultiplierBound⟩ := hvalues
  rw [mem_parameterRegion]
  exact ⟨AdmissibleParameters.ofBase hm base, hbeta, hrho, hdelta,
    hmultiplierBound⟩

/-- Under common initialization, the derived deterministic NR-LALM region is
contained in the NR-LALM+SOC region. -/
theorem initializedParameterRegion_mono
    (h : EqualityConstrained.Regularity f c)
    (hm : 0 < m) (beta rho : NNRealˣ)
    (x₀ : EuclideanSpace ℝ (Fin n))
    (multiplier₀ : EuclideanSpace ℝ (Fin m)) :
    LALM.initializedParameterRegion h beta rho x₀ multiplier₀ ⊆
      initializedParameterRegion h beta rho x₀ multiplier₀ := by
  intro values hvalues
  rw [LALM.mem_initializedParameterRegion] at hvalues
  obtain ⟨base, hbeta, hrho, hdelta, hmultiplierBound⟩ := hvalues
  rw [mem_initializedParameterRegion]
  exact ⟨Parameters.ofBase hm base, hbeta, hrho, hdelta,
    hmultiplierBound⟩

/-- The corrected parameter region is nonempty exactly
when an admissible certificate has the prescribed proximal and penalty parameters. -/
theorem parameterRegion_nonempty_iff
    (h : EqualityConstrained.Regularity f c) (beta rho : NNRealˣ) :
    (parameterRegion h beta rho).Nonempty ↔
      ∃ params : AdmissibleParameters h,
        params.beta = beta ∧ params.rho = rho := by
  constructor
  · -- Forget the varying coordinates of a point already in the region.
    rintro ⟨values, values_mem⟩
    rw [mem_parameterRegion] at values_mem
    obtain ⟨params, params_beta, params_rho, params_delta, params_multiplierBound⟩ :=
      values_mem
    exact ⟨params, params_beta, params_rho⟩
  · -- Use the certificate's own radius and multiplier bound as a region point.
    rintro ⟨params, params_beta, params_rho⟩
    refine ⟨(params.delta, params.multiplierBound), ?_⟩
    rw [mem_parameterRegion]
    exact ⟨params, params_beta, params_rho, rfl, rfl⟩

end Correction

end LALM
