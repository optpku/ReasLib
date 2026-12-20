/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Def
public import Mathlib.Probability.Moments.Covariance
public import Mathlib.Probability.Notation

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Moments.Variance
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Finite-dimensional laws of centered Gaussian processes

Two centered real Gaussian processes with the same covariance kernel have
identical finite-dimensional distributions, even when defined on different
probability spaces. The proof transports each finite coordinate vector to
Euclidean space and identifies its characteristic function from the mean
and covariance.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course* (2020), Chapter 21.
-/

public section

open MeasureTheory
open scoped ProbabilityTheory

namespace ProbabilityTheory

universe u v w

variable {T : Type u} {Ω : Type v} {Ω' : Type w}
variable [MeasurableSpace Ω] [MeasurableSpace Ω']

set_option backward.isDefEq.respectTransparency false in
/-- The Gaussian laws of two finite coordinate vectors transported to `PiLp 2` agree when
the coordinate means are zero and the covariance kernels agree. -/
private lemma finiteDimensionalToLpLaw_eq_of_centered_covariance
    {P : Measure Ω} {Q : Measure Ω'}
    {X : T → Ω → ℝ} {Y : T → Ω' → ℝ}
    (I : Finset T)
    (hLawX : HasGaussianLaw (fun ω ↦ WithLp.toLp 2 (fun i : I ↦ X i ω)) P)
    (hLawY : HasGaussianLaw (fun ω ↦ WithLp.toLp 2 (fun i : I ↦ Y i ω)) Q)
    (hMemX : ∀ i : I, MemLp (X i) 2 P)
    (hMemY : ∀ i : I, MemLp (Y i) 2 Q)
    (hX_centered : ∀ t, P[X t] = 0)
    (hY_centered : ∀ t, Q[Y t] = 0)
    (hcov : ∀ s t, cov[X s, X t; P] = cov[Y s, Y t; Q]) :
    P.map (fun ω ↦ WithLp.toLp 2 (fun i : I ↦ X i ω)) =
      Q.map (fun ω ↦ WithLp.toLp 2 (fun i : I ↦ Y i ω)) := by
  have hFiniteP : IsFiniteMeasure P :=
    ⟨by simp [hLawX.isProbabilityMeasure.1]⟩
  have hFiniteQ : IsFiniteMeasure Q :=
    ⟨by simp [hLawY.isProbabilityMeasure.1]⟩
  have hInnerX (t : PiLp 2 (fun _ : I ↦ ℝ)) :
      (fun ω ↦ inner ℝ t (WithLp.toLp 2 (fun i : I ↦ X i ω))) = fun ω ↦ ∑ i, t i * X i ω := by
    ext ω
    simp [PiLp.inner_apply, mul_comm]
  have hInnerY (t : PiLp 2 (fun _ : I ↦ ℝ)) :
      (fun ω ↦ inner ℝ t (WithLp.toLp 2 (fun i : I ↦ Y i ω))) = fun ω ↦ ∑ i, t i * Y i ω := by
    ext ω
    simp [PiLp.inner_apply, mul_comm]
  have hMeanX (t : PiLp 2 (fun _ : I ↦ ℝ)) :
      P[fun ω ↦ ∑ i, t i * X i ω] = 0 := by
    rw [integral_finsetSum]
    · simp_rw [integral_const_mul, hX_centered, mul_zero]
      simp
    · intro i _
      exact ((hMemX i).integrable (by norm_num)).const_mul _
  have hMeanY (t : PiLp 2 (fun _ : I ↦ ℝ)) :
      Q[fun ω ↦ ∑ i, t i * Y i ω] = 0 := by
    rw [integral_finsetSum]
    · simp_rw [integral_const_mul, hY_centered, mul_zero]
      simp
    · intro i _
      exact ((hMemY i).integrable (by norm_num)).const_mul _
  have hVarX (t : PiLp 2 (fun _ : I ↦ ℝ)) :
      Var[fun ω ↦ ∑ i, t i * X i ω; P] =
        ∑ i, ∑ j, t i * t j * cov[X i, X j; P] := by
    rw [@variance_fun_sum _ _ P _ _ hFiniteP inferInstance
      (fun i ↦ (hMemX i).const_mul _)]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [covariance_const_mul_left, covariance_const_mul_right]
    ring
  have hVarY (t : PiLp 2 (fun _ : I ↦ ℝ)) :
      Var[fun ω ↦ ∑ i, t i * Y i ω; Q] =
        ∑ i, ∑ j, t i * t j * cov[Y i, Y j; Q] := by
    rw [@variance_fun_sum _ _ Q _ _ hFiniteQ inferInstance
      (fun i ↦ (hMemY i).const_mul _)]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [covariance_const_mul_left, covariance_const_mul_right]
    ring
  -- Characteristic functions of Gaussian laws are determined by the means and variances of all
  -- linear combinations of the coordinates.
  refine @Measure.ext_of_charFun _ _ _ _ inferInstance inferInstance inferInstance
    inferInstance inferInstance
    (@Measure.isFiniteMeasure_map _ _ _ _ P hFiniteP _)
    (@Measure.isFiniteMeasure_map _ _ _ _ Q hFiniteQ _) ?_
  funext t
  rw [hLawX.charFun_map_eq, hLawY.charFun_map_eq, hInnerX, hInnerY, hMeanX, hMeanY, hVarX, hVarY]
  congr 1
  simp_rw [hcov]

-- Proof sketch: for a finite index set `I`, the finite-dimensional laws
-- `P.map (fun ω ↦ I.restrict (X · ω))` and `Q.map (fun ω ↦ I.restrict (Y · ω))` are Gaussian by
-- `IsGaussianProcess.hasGaussianLaw`; centeredness identifies their means with `0`, and the
-- covariance-function hypothesis identifies their covariance bilinear forms, so equality follows
-- from the finite-dimensional uniqueness of Gaussian laws by mean and covariance.
/-- Two real-valued Gaussian processes with zero coordinate means and the same covariance
function have equal pushforward laws on every finite set of coordinates, even when defined
on different sample spaces. -/
theorem finiteDimensionalDistributions_eq_of_centered_gaussian_covariance
    {P : Measure Ω} {Q : Measure Ω'}
    {X : T → Ω → ℝ} {Y : T → Ω' → ℝ}
    (hX : IsGaussianProcess X P) (hY : IsGaussianProcess Y Q)
    (hX_centered : ∀ t, P[X t] = 0)
    (hY_centered : ∀ t, Q[Y t] = 0)
    (hcov : ∀ s t, cov[X s, X t; P] = cov[Y s, Y t; Q])
    (I : Finset T) :
    P.map (fun ω ↦ I.restrict (X · ω)) = Q.map (fun ω ↦ I.restrict (Y · ω)) := by
  let hRestrictLawX : HasGaussianLaw (fun ω ↦ I.restrict (X · ω)) P := hX.hasGaussianLaw I
  let hRestrictLawY : HasGaussianLaw (fun ω ↦ I.restrict (Y · ω)) Q := hY.hasGaussianLaw I
  have hMemX : ∀ i : I, MemLp (X i) 2 P := fun i ↦ by
    simpa using (hRestrictLawX.eval i).memLp_two
  have hMemY : ∀ i : I, MemLp (Y i) 2 Q := fun i ↦ by
    simpa using (hRestrictLawY.eval i).memLp_two
  let e : (I → ℝ) ≃L[ℝ] PiLp 2 (fun _ : I ↦ ℝ) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : I ↦ ℝ)).symm
  have he : MeasurableEmbedding e := e.toHomeomorph.measurableEmbedding
  have hLawX :
      HasGaussianLaw (fun ω ↦ WithLp.toLp 2 (fun i : I ↦ X i ω)) P := by
    -- Transport the restricted law to the Hilbert-space model where Gaussian uniqueness applies.
    exact HasGaussianLaw.toLp_pi (X := fun i : I ↦ X i) 2 hRestrictLawX
  have hLawY :
      HasGaussianLaw (fun ω ↦ WithLp.toLp 2 (fun i : I ↦ Y i ω)) Q := by
    -- The same transport is used for the second process.
    exact HasGaussianLaw.toLp_pi (X := fun i : I ↦ Y i) 2 hRestrictLawY
  -- Compare the laws after the measurable embedding `e`; injectivity then gives the original claim.
  refine (MeasurableEmbedding.map_injective he) ?_
  rw [AEMeasurable.map_map_of_aemeasurable e.continuous.measurable.aemeasurable
      hRestrictLawX.aemeasurable,
    AEMeasurable.map_map_of_aemeasurable e.continuous.measurable.aemeasurable
      hRestrictLawY.aemeasurable]
  change P.map (fun ω ↦ WithLp.toLp 2 (fun i : I ↦ X i ω)) =
    Q.map (fun ω ↦ WithLp.toLp 2 (fun i : I ↦ Y i ω))
  exact finiteDimensionalToLpLaw_eq_of_centered_covariance I hLawX hLawY hMemX hMemY
    hX_centered hY_centered hcov

end ProbabilityTheory
