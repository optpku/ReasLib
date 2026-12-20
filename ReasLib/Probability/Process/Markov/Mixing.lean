/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Probability.Kernel.Matrix
public import ReasLib.Probability.Process.Markov.Coupling
public import ReasLib.MeasureTheory.Measure.TotalVariation
import ReasLib.Probability.Process.Markov.Matrix
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Total variation bounds from successful Markov couplings

For a successful coupling, the total variation distance between two
`n`-step laws is bounded by the probability that the coupled chains
disagree at time `n`, averaged over independently drawn starting states
from the two initial laws. Since the disagreement probability tends to
zero for each pair of starting states, dominated convergence yields
vanishing total variation distance for arbitrary initial distributions.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course* (2020), Chapter 18.
-/

public section

open Filter MeasureTheory
open scoped ENNReal ProbabilityTheory Topology

noncomputable section

universe u v

namespace ProbabilityTheory

variable {E : Type u} [MeasurableSpace E] [DiscreteMeasurableSpace E]

variable {Ω : Type v} [MeasurableSpace Ω]
variable {p : E → E → ℝ≥0∞}
variable {P : E × E → ProbabilityMeasure Ω} {Z : ℕ → Ω → E × E}

/-- A successful coupling for `p` implies that every row of the matrix kernel is a
probability measure. -/
private theorem discreteMatrixKernel_isMarkovKernel_of_successfulCoupling
    (hsuccess : IsSuccessfulMarkovCoupling p P Z) :
    IsMarkovKernel (discreteMatrixKernel p) := by
  constructor
  intro x
  have h := (hsuccess.fst_realization x).semigroup.isMarkovKernel 1
  rw [pow_one] at h
  exact h.isProbabilityMeasure x

/-- Bounded measurable test functions are integrable against every evolved law
`nStepLaw p μ n`. -/
private theorem integrable_nStepLaw_of_norm_le_one
    [IsMarkovKernel (discreteMatrixKernel p)]
    {f : E → ℝ} (hf_meas : Measurable f) (hf_bound : ∀ x, ‖f x‖ ≤ 1)
    (μ : ProbabilityMeasure E) (n : ℕ) :
    Integrable f (nStepLaw p μ n : Measure E) := by
  refine Integrable.of_bound hf_meas.aestronglyMeasurable 1 ?_
  exact ae_of_all _ hf_bound

/-- Integrating a bounded measurable observable against the evolved law
`nStepLaw p μ n` is the same as averaging its kernel-row expectations against the initial law
`μ`. -/
private theorem integral_nStepLaw_eq_integral_kernel
    [IsMarkovKernel (discreteMatrixKernel p)]
    {f : E → ℝ} (hf_meas : Measurable f) (hf_bound : ∀ x, ‖f x‖ ≤ 1)
    (μ : ProbabilityMeasure E) (n : ℕ) :
    ∫ z, f z ∂(nStepLaw p μ n : Measure E) =
      ∫ x, ∫ z, f z ∂((discreteMatrixKernel p ^ n) x) ∂(μ : Measure E) := by
  let κn : Kernel E E := discreteMatrixKernel p ^ n
  let κμ : Kernel Unit E := ProbabilityTheory.Kernel.const Unit (μ : Measure E)
  have hcomp : κn ∘ₘ (μ : Measure E) = (κn ∘ₖ κμ) () := by
    simpa [κμ] using
      (MeasureTheory.Measure.comp_eq_comp_const_apply (κ := κn) (μ := (μ : Measure E)))
  have hint : Integrable f ((κn ∘ₖ κμ) ()) := by
    -- The evolved law is a kernel composition over `Unit`.
    rw [← hcomp]
    simpa [κn] using (integrable_nStepLaw_of_norm_le_one (p := p) hf_meas hf_bound μ n)
  calc
    ∫ z, f z ∂(nStepLaw p μ n : Measure E)
      = ∫ z, f z ∂(κn ∘ₘ (μ : Measure E)) := by
          simp [κn]
    _ = ∫ z, f z ∂((κn ∘ₖ κμ) ()) := by
          rw [hcomp]
    _ = ∫ x, ∫ z, f z ∂κn x ∂κμ () := by
          simpa using
            (ProbabilityTheory.Kernel.integral_comp
              (η := κn) (κ := κμ) (a := ()) hint)
    _ = ∫ x, ∫ z, f z ∂((discreteMatrixKernel p ^ n) x) ∂(μ : Measure E) := by
          simp [κn, κμ]

/-- The real probability of disagreement at time `n` under the starting law `P (x, y)`
is at most `1`. -/
private theorem disagreementProbReal_le_one
    (P : E × E → ProbabilityMeasure Ω) (Z : ℕ → Ω → E × E)
    (n : ℕ) (x y : E) :
    (P (x, y) : Measure Ω).real {ω | (Z n ω).1 ≠ (Z n ω).2} ≤ 1 := by
  exact measureReal_le_one

/-- Under a successful coupling, the difference of two bounded test function expectations after `n` steps is controlled by twice the current disagreement
probability. -/
private theorem successfulCoupling_testFunctionDifference_le_twoMul_disagreementProb
    (hsuccess : IsSuccessfulMarkovCoupling p P Z)
    {f : E → ℝ} (hf_meas : Measurable f) (hf_bound : ∀ x, ‖f x‖ ≤ 1)
    (x y : E) (n : ℕ) :
    ∫ z, f z ∂((discreteMatrixKernel p ^ n) x) -
        ∫ z, f z ∂((discreteMatrixKernel p ^ n) y) ≤
      2 * (P (x, y) : Measure Ω).real {ω | (Z n ω).1 ≠ (Z n ω).2} := by
  let μΩ : Measure Ω := (P (x, y) : Measure Ω)
  let X₁ : ℕ → Ω → E := fun m ω ↦ (Z m ω).1
  let X₂ : ℕ → Ω → E := fun m ω ↦ (Z m ω).2
  have hreal₁ :
      IsMarkovProcessRealization (fun m : ℕ ↦ discreteMatrixKernel p ^ m)
        (fun x' ↦ P (x', y)) X₁ := by
    simpa [X₁] using hsuccess.fst_realization y
  have hreal₂ :
      IsMarkovProcessRealization (fun m : ℕ ↦ discreteMatrixKernel p ^ m)
        (fun y' ↦ P (x, y')) X₂ := by
    simpa [X₂] using hsuccess.snd_realization x
  have hcoordInt₁ : Integrable (fun ω ↦ f (X₁ n ω)) μΩ := by
    refine Integrable.of_bound
      ((hf_meas.comp (hreal₁.measurable_process n)).aestronglyMeasurable) 1 ?_
    exact ae_of_all _ fun ω ↦ hf_bound (X₁ n ω)
  have hcoordInt₂ : Integrable (fun ω ↦ f (X₂ n ω)) μΩ := by
    refine Integrable.of_bound
      ((hf_meas.comp (hreal₂.measurable_process n)).aestronglyMeasurable) 1 ?_
    exact ae_of_all _ fun ω ↦ hf_bound (X₂ n ω)
  have hdiffInt : Integrable (fun ω ↦ f (X₁ n ω) - f (X₂ n ω)) μΩ :=
    hcoordInt₁.sub hcoordInt₂
  have hgap :
      ∫ z, f z ∂((discreteMatrixKernel p ^ n) x) -
          ∫ z, f z ∂((discreteMatrixKernel p ^ n) y) =
        μΩ[fun ω ↦ f (X₁ n ω) - f (X₂ n ω)] := by
    calc
      ∫ z, f z ∂((discreteMatrixKernel p ^ n) x) -
          ∫ z, f z ∂((discreteMatrixKernel p ^ n) y)
        = μΩ[fun ω ↦ f (X₁ n ω)] - μΩ[fun ω ↦ f (X₂ n ω)] := by
            rw [show ∫ z, f z ∂((discreteMatrixKernel p ^ n) x) =
                μΩ[fun ω ↦ f (X₁ n ω)] by
                  simpa [μΩ, X₁] using
                    (markovRealization_integral_comp_transition_eq
                      (p := p) (P := fun x' ↦ P (x', y)) (X := X₁) (hReal := hreal₁) (g := f) x n).symm,
              show ∫ z, f z ∂((discreteMatrixKernel p ^ n) y) =
                μΩ[fun ω ↦ f (X₂ n ω)] by
                  simpa [μΩ, X₂] using
                    (markovRealization_integral_comp_transition_eq
                      (p := p) (P := fun y' ↦ P (x, y')) (X := X₂) (hReal := hreal₂) (g := f) y n).symm]
      _ = μΩ[fun ω ↦ f (X₁ n ω) - f (X₂ n ω)] := by
            rw [integral_sub hcoordInt₁ hcoordInt₂]
  have habs :
      μΩ[fun ω ↦ |f (X₁ n ω) - f (X₂ n ω)|] ≤
        2 * μΩ.real {ω | X₁ n ω ≠ X₂ n ω} := by
    simpa [X₁, X₂, mul_comm, mul_left_comm, mul_assoc] using
      (integral_abs_coordDifference_le_twoMul_disagreementProb
        (μ := μΩ) (f := f) (X := X₁ n) (Y := X₂ n) (R := 1)
        (hX := hreal₁.measurable_process n) (hY := hreal₂.measurable_process n)
        (hR := by positivity)
        (hbound := fun z ↦ by simpa using hf_bound z)
        (hintegrable := hdiffInt))
  calc
    ∫ z, f z ∂((discreteMatrixKernel p ^ n) x) -
        ∫ z, f z ∂((discreteMatrixKernel p ^ n) y)
      = μΩ[fun ω ↦ f (X₁ n ω) - f (X₂ n ω)] := hgap
    _ ≤ μΩ[fun ω ↦ |f (X₁ n ω) - f (X₂ n ω)|] := by
          exact integral_mono_ae hdiffInt hdiffInt.norm (ae_of_all _ fun ω ↦ le_abs_self _)
    _ ≤ 2 * μΩ.real {ω | X₁ n ω ≠ X₂ n ω} := habs
    _ = 2 * (P (x, y) : Measure Ω).real {ω | (Z n ω).1 ≠ (Z n ω).2} := by
          simp [μΩ, X₁, X₂]

/-- Averaging the pointwise coupling estimate over two initial laws
controls the dual test-function gap between the evolved laws. -/
private theorem averagedTestFunctionDifference_le_twoMul_disagreementAverage
    [IsMarkovKernel (discreteMatrixKernel p)]
    (hsuccess : IsSuccessfulMarkovCoupling p P Z)
    (μ ν : ProbabilityMeasure E)
    {f : E → ℝ} (hf_meas : Measurable f) (hf_bound : ∀ x, ‖f x‖ ≤ 1)
    (n : ℕ) :
    ∫ z, f z ∂(nStepLaw p μ n : Measure E) -
        ∫ z, f z ∂(nStepLaw p ν n : Measure E) ≤
      2 * ∫ x, ∫ y,
          (P (x, y) : Measure Ω).real {ω | (Z n ω).1 ≠ (Z n ω).2}
        ∂(ν : Measure E) ∂(μ : Measure E) := by
  let a : E → ℝ := fun x ↦ ∫ z, f z ∂((discreteMatrixKernel p ^ n) x)
  let D : E → E → ℝ := fun x y ↦
    (P (x, y) : Measure Ω).real {ω | (Z n ω).1 ≠ (Z n ω).2}
  have ha_bound : ∀ x, ‖a x‖ ≤ 1 := by
    intro x
    simpa [a] using
      (norm_integral_le_of_norm_le_const
        (μ := ((discreteMatrixKernel p ^ n) x)) (C := 1) (ae_of_all _ hf_bound))
  have ha_intμ : Integrable a (μ : Measure E) := by
    refine Integrable.of_bound (Measurable.of_discrete.aestronglyMeasurable) 1 ?_
    exact ae_of_all _ ha_bound
  have ha_intν : Integrable a (ν : Measure E) := by
    refine Integrable.of_bound (Measurable.of_discrete.aestronglyMeasurable) 1 ?_
    exact ae_of_all _ ha_bound
  have hD_nonneg : ∀ x y, 0 ≤ D x y := by
    intro x y
    exact ENNReal.toReal_nonneg
  have hD_le_one : ∀ x y, D x y ≤ 1 := by
    intro x y
    simpa [D] using disagreementProbReal_le_one (P := P) (Z := Z) n x y
  have hInnerAvgInt :
      ∀ x, Integrable (fun y ↦ 2 * D x y) (ν : Measure E) := by
    intro x
    refine Integrable.of_bound (Measurable.of_discrete.aestronglyMeasurable) 2 ?_
    exact ae_of_all _ fun y ↦ by
      have hDy := hD_le_one x y
      have hDy_nonneg := hD_nonneg x y
      have hnorm : ‖2 * D x y‖ = 2 * D x y := by
        rw [Real.norm_of_nonneg]
        positivity
      rw [hnorm]
      nlinarith
  have hAverageInt :
      Integrable
        (fun x ↦ ∫ y, 2 * D x y ∂(ν : Measure E))
        (μ : Measure E) := by
    refine Integrable.of_bound (Measurable.of_discrete.aestronglyMeasurable) 2 ?_
    exact ae_of_all _ fun x ↦ by
      have hnonneg :
          0 ≤ ∫ y, 2 * D x y ∂(ν : Measure E) := by
        exact MeasureTheory.integral_nonneg_of_ae <|
          ae_of_all _ fun y ↦ mul_nonneg (by norm_num) (hD_nonneg x y)
      have hle :
          ∫ y, 2 * D x y ∂(ν : Measure E) ≤ 2 := by
        have hmono :
            ∫ y, 2 * D x y ∂(ν : Measure E) ≤ ∫ y, (2 : ℝ) ∂(ν : Measure E) :=
          integral_mono_ae
            (hInnerAvgInt x)
            (integrable_const 2)
            (ae_of_all _ fun y ↦ by
              have hDy := hD_le_one x y
              nlinarith)
        simpa using hmono
      simpa [Real.norm_of_nonneg hnonneg] using hle
  have hDInnerInt : ∀ x, Integrable (fun y ↦ D x y) (ν : Measure E) := by
    intro x
    refine Integrable.of_bound (Measurable.of_discrete.aestronglyMeasurable) 1 ?_
    exact ae_of_all _ fun y ↦ by
      have hDy_nonneg := hD_nonneg x y
      have hDy := hD_le_one x y
      simpa [Real.norm_of_nonneg hDy_nonneg] using hDy
  have hDAverageInt :
      Integrable
        (fun x ↦ ∫ y, D x y ∂(ν : Measure E))
        (μ : Measure E) := by
    refine Integrable.of_bound (Measurable.of_discrete.aestronglyMeasurable) 1 ?_
    exact ae_of_all _ fun x ↦ by
      have hnonneg :
          0 ≤ ∫ y, D x y ∂(ν : Measure E) := by
        exact MeasureTheory.integral_nonneg_of_ae <| ae_of_all _ fun y ↦ hD_nonneg x y
      have hle :
          ∫ y, D x y ∂(ν : Measure E) ≤ 1 := by
        have hmono :
            ∫ y, D x y ∂(ν : Measure E) ≤ ∫ y, (1 : ℝ) ∂(ν : Measure E) :=
          integral_mono_ae
            (hDInnerInt x)
            (integrable_const 1)
            (ae_of_all _ fun y ↦ hD_le_one x y)
        simpa using hmono
      simpa [Real.norm_of_nonneg hnonneg] using hle
  calc
    ∫ z, f z ∂(nStepLaw p μ n : Measure E) -
        ∫ z, f z ∂(nStepLaw p ν n : Measure E)
      = ∫ x, a x - ∫ y, a y ∂(ν : Measure E) ∂(μ : Measure E) := by
          rw [integral_nStepLaw_eq_integral_kernel (p := p) hf_meas hf_bound μ n,
            integral_nStepLaw_eq_integral_kernel (p := p) hf_meas hf_bound ν n,
            integral_sub ha_intμ (integrable_const _)]
          simp [a]
    _ ≤ ∫ x, ∫ y, 2 * D x y ∂(ν : Measure E) ∂(μ : Measure E) := by
          refine integral_mono_ae (ha_intμ.sub (integrable_const _)) hAverageInt ?_
          exact ae_of_all _ fun x ↦ by
            have hxeq :
                a x - ∫ y, a y ∂(ν : Measure E) =
                  ∫ y, (a x - a y) ∂(ν : Measure E) := by
              rw [integral_sub (integrable_const _) ha_intν]
              simp
            -- Proof comment: freeze the centered identity before applying the pointwise
            -- successful-coupling estimate inside the inner integral.
            have hpoint :
                a x - ∫ y, a y ∂(ν : Measure E) ≤ ∫ y, 2 * D x y ∂(ν : Measure E) := by
              rw [hxeq]
              exact integral_mono_ae
                ((integrable_const _).sub ha_intν)
                (hInnerAvgInt x)
                (ae_of_all _ fun y ↦ by
                  simpa [a, D] using
                    (successfulCoupling_testFunctionDifference_le_twoMul_disagreementProb
                      (P := P) (Z := Z) hsuccess hf_meas hf_bound x y n))
            simpa using hpoint
    _ = 2 * ∫ x, ∫ y,
          (P (x, y) : Measure Ω).real {ω | (Z n ω).1 ≠ (Z n ω).2}
        ∂(ν : Measure E) ∂(μ : Measure E) := by
          calc
            ∫ x, ∫ y, 2 * D x y ∂(ν : Measure E) ∂(μ : Measure E)
              = ∫ x, 2 * ∫ y, D x y ∂(ν : Measure E) ∂(μ : Measure E) := by
                  refine integral_congr_ae <| ae_of_all _ fun x ↦ ?_
                  have hpoint :
                      ∫ y, 2 * D x y ∂(ν : Measure E) =
                        2 * ∫ y, D x y ∂(ν : Measure E) := by
                    rw [integral_const_mul]
                  simpa using hpoint
            _ = 2 * ∫ x, ∫ y, D x y ∂(ν : Measure E) ∂(μ : Measure E) := by
                  rw [integral_const_mul]
            _ = 2 * ∫ x, ∫ y,
                  (P (x, y) : Measure Ω).real {ω | (Z n ω).1 ≠ (Z n ω).2}
                ∂(ν : Measure E) ∂(μ : Measure E) := by
                  simp [D]

/-- For a successful coupling, the total variation distance between the `n`-step laws
is bounded by the probability of disagreement at time `n`, averaged over the
initial laws `μ` and `ν`. -/
theorem nStepTotalVariationDistance_le_disagreementAverage
    [IsMarkovKernel (discreteMatrixKernel p)]
    (hsuccess : IsSuccessfulMarkovCoupling p P Z) (μ ν : ProbabilityMeasure E) (n : ℕ) :
    totalVariationDistance (nStepLaw p μ n) (nStepLaw p ν n) ≤
      ∫ x, ∫ y, (P (x, y) : Measure Ω).real {ω | (Z n ω).1 ≠ (Z n ω).2}
        ∂(ν : Measure E) ∂(μ : Measure E) := by
  let S : Set ℝ := {r : ℝ | ∃ f : E → ℝ,
    Measurable f ∧
      (∀ x, ‖f x‖ ≤ 1) ∧
      r = ∫ x, f x ∂(nStepLaw p μ n : Measure E) -
        ∫ x, f x ∂(nStepLaw p ν n : Measure E)}
  let average : ℝ :=
    ∫ x, ∫ y, (P (x, y) : Measure Ω).real {ω | (Z n ω).1 ≠ (Z n ω).2}
      ∂(ν : Measure E) ∂(μ : Measure E)
  have hS_nonempty : S.Nonempty :=
    ⟨0, fun _ : E ↦ 0, measurable_const, by simp, by simp⟩
  have hupper : ∀ r ∈ S, r ≤ 2 * average := by
    intro r hr
    rcases hr with ⟨f, hf_meas, hf_bound, rfl⟩
    exact averagedTestFunctionDifference_le_twoMul_disagreementAverage
      hsuccess μ ν hf_meas hf_bound n
  have hsSup_le : sSup S ≤ 2 * average := csSup_le hS_nonempty hupper
  rw [totalVariationDistance_eq_sSup_bounded_measurable]
  change sSup S / 2 ≤ average
  linarith

/-- If the transition matrix `p` admits a successful coupling, then the total
variation distance between the `n`-step laws started from any two initial distributions tends to
`0`. -/
theorem nStepTotalVariationDistance_tendsto_zero_of_hasSuccessfulCoupling
    [IsMarkovKernel (discreteMatrixKernel p)]
    (hcoupling : HasSuccessfulCoupling.{u, v} p) (μ ν : ProbabilityMeasure E) :
    Tendsto
      (fun n : ℕ ↦ totalVariationDistance (nStepLaw p μ n) (nStepLaw p ν n))
      atTop (𝓝 0) := by
  rcases hcoupling.exists_successfulCoupling with ⟨Ω, mΩ, P, Z, hsuccess⟩
  let D : ℕ → E → E → ℝ := fun n x y ↦
    (P (x, y) : Measure Ω).real {ω | (Z n ω).1 ≠ (Z n ω).2}
  let G : ℕ → E → ℝ := fun n x ↦ ∫ y, D n x y ∂(ν : Measure E)
  have hD_nonneg : ∀ n x y, 0 ≤ D n x y := by
    intro n x y
    exact ENNReal.toReal_nonneg
  have hD_le_one : ∀ n x y, D n x y ≤ 1 := by
    intro n x y
    simpa [D] using disagreementProbReal_le_one (P := P) (Z := Z) n x y
  have hD_tendsto : ∀ x y, Tendsto (fun n : ℕ ↦ D n x y) atTop (𝓝 0) := by
    intro x y
    simpa [D, Measure.real] using
      ((ENNReal.tendsto_toReal_zero_iff
        (fun n ↦ measure_ne_top (P (x, y) : Measure Ω) {ω | (Z n ω).1 ≠ (Z n ω).2})).2
        (successfulCoupling_disagreementProb_tendsto_zero
          (Ω := Ω) (p := p) (P := P) (Z := Z) hsuccess x y))
  have hG_tendsto : ∀ x, Tendsto (fun n : ℕ ↦ G n x) atTop (𝓝 0) := by
    intro x
    simpa [G] using
      (MeasureTheory.tendsto_integral_of_dominated_convergence
        (μ := (ν : Measure E)) (f := fun _ ↦ 0)
        (bound := fun _ : E ↦ (1 : ℝ))
        (F_measurable := fun n ↦
          (Measurable.of_discrete : Measurable (D n x)).aestronglyMeasurable)
        (bound_integrable := integrable_const 1)
        (h_bound := fun n ↦
          ae_of_all _ fun y ↦ by
            have hDy_nonneg := hD_nonneg n x y
            have hDy := hD_le_one n x y
            simpa [Real.norm_of_nonneg hDy_nonneg] using hDy)
        (h_lim := ae_of_all _ fun y ↦ hD_tendsto x y))
  have hAverage_tendsto :
      Tendsto (fun n : ℕ ↦ ∫ x, G n x ∂(μ : Measure E)) atTop (𝓝 0) := by
    simpa [G] using
      (MeasureTheory.tendsto_integral_of_dominated_convergence
        (μ := (μ : Measure E)) (f := fun _ ↦ 0)
        (bound := fun _ : E ↦ (1 : ℝ))
        (F_measurable := fun n ↦
          (Measurable.of_discrete : Measurable (G n)).aestronglyMeasurable)
        (bound_integrable := integrable_const 1)
        (h_bound := fun n ↦
          ae_of_all _ fun x ↦ by
            have hIntDx : Integrable (fun y ↦ D n x y) (ν : Measure E) := by
              refine Integrable.of_bound
                (Measurable.of_discrete.aestronglyMeasurable) 1 ?_
              exact ae_of_all _ fun y ↦ by
                have hDy_nonneg := hD_nonneg n x y
                have hDy := hD_le_one n x y
                simpa [Real.norm_of_nonneg hDy_nonneg] using hDy
            have hnonneg : 0 ≤ G n x := by
              simpa [G] using
                (MeasureTheory.integral_nonneg_of_ae <|
                  ae_of_all _ fun y ↦ hD_nonneg n x y)
            have hle : G n x ≤ 1 := by
              have hmono :
                  ∫ y, D n x y ∂(ν : Measure E) ≤ ∫ y, (1 : ℝ) ∂(ν : Measure E) :=
                integral_mono_ae
                  hIntDx
                  (integrable_const 1)
                  (ae_of_all _ fun y ↦ hD_le_one n x y)
              simpa [G] using hmono
            simpa [Real.norm_of_nonneg hnonneg] using hle)
        (h_lim := ae_of_all _ fun x ↦ hG_tendsto x))
  have htv_le (n : ℕ) :
      totalVariationDistance (nStepLaw p μ n) (nStepLaw p ν n) ≤
        ∫ x, G n x ∂(μ : Measure E) :=
    nStepTotalVariationDistance_le_disagreementAverage hsuccess μ ν n
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hAverage_tendsto
    (fun n ↦ by
      rw [totalVariationDistance_eq_half_totalVariationNorm]
      positivity) htv_le

end ProbabilityTheory
