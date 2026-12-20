/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Probability.Process.Markov.TransitionLaw
public import ReasLib.Probability.Process.CoxIngersollRoss
import ReasLib.Probability.LaplaceTransform
import ReasLib.Probability.Process.Markov.SemigroupPath
import Mathlib.MeasureTheory.Measure.DiracProba
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Feller branching transition kernels

A Feller branching kernel row started at `x` has Laplace transform
`exp (-x * λ / (1 + t * λ))` at time `t`, the Cox–Ingersoll–Ross
transform at coefficient two. This identity gives mass one, the Dirac row
at time zero, and composition by addition of times. Such a family forms a
Markov semigroup and admits a time-homogeneous Markov process realization.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 21.
-/

public section

open Filter MeasureTheory
open scoped BigOperators ProbabilityTheory Topology

universe u

namespace ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The kernel row at each starting state `x` and time `t` has the Feller branching Laplace
transform `exp (-x * l / (1 + l * t))` for every nonnegative parameter `l`. -/
@[expose] def HasFellerBranchingLaplaceRows (κ : NNReal → Kernel NNReal NNReal) : Prop :=
  ∀ x t lam : NNReal,
    ∫ y, Real.exp (-((lam : ℝ) * (y : ℝ))) ∂κ t x =
      Real.exp (-((lam : ℝ) * (x : ℝ)) / (((lam : ℝ) * (t : ℝ)) + 1))

/-- The Laplace integral of a Feller branching kernel row is the CIR transform at coefficient two. -/
theorem HasFellerBranchingLaplaceRows.integral_exp
    {κ : NNReal → Kernel NNReal NNReal} (hκ : HasFellerBranchingLaplaceRows κ)
    (x t l : NNReal) :
    ∫ y, Real.exp (-((l : ℝ) * (y : ℝ))) ∂κ t x = cirLaplaceTransform 2 t x l := by
  rw [cirLaplaceTransform_gamma_two]
  simpa [neg_div, mul_comm, mul_left_comm, mul_assoc] using hκ x t l

/-- Multiplying the future Laplace factor by the present exponential
weight simply adds the two coefficients in the exponent. -/
theorem fellerLaplaceTransform_mul_exp (t y l a : NNReal) :
    ProbabilityTheory.cirLaplaceTransform 2 t y l *
        Real.exp (-((a : ℝ) * (y : ℝ))) =
      Real.exp (-((((a : ℝ) + (l : ℝ) / (((l : ℝ) * (t : ℝ)) + 1)) * (y : ℝ)))) := by
  -- Proof comment: rewrite the branching-diffusion Laplace factor explicitly and then combine the
  -- two exponentials into one by collecting the coefficient of `y`.
  rw [ProbabilityTheory.cirLaplaceTransform_gamma_two]
  have hden : (((l : ℝ) * (t : ℝ)) + 1) ≠ 0 := by
    positivity
  rw [← Real.exp_add]
  congr 1
  field_simp [hden]
  ring

/-- If the prescribed transition kernels have Feller branching Laplace transforms, each
process marginal has the same Laplace transform as its corresponding kernel row. -/
theorem HasMarkovKernelTransitions.fellerLaplaceTransform
    {κ : NNReal → Kernel NNReal NNReal}
    {P : NNReal → ProbabilityMeasure Ω} {Y : NNReal → Ω → NNReal}
    (hY : HasMarkovKernelTransitions κ P Y) (hκ : HasFellerBranchingLaplaceRows κ)
    (x t l : NNReal) :
    ∫ ω, Real.exp (-((l : ℝ) * (Y t ω : ℝ))) ∂(P x : Measure Ω) =
      ProbabilityTheory.cirLaplaceTransform 2 t x l := by
  let laplaceWeight : NNReal → ℝ := fun y ↦ Real.exp (-((l : ℝ) * (y : ℝ)))
  have hlaplaceWeight_meas : Measurable laplaceWeight := by
    -- Proof comment: the Laplace observable is a continuous function of the state variable.
    exact
      Real.continuous_exp.measurable.comp
        (((continuous_subtype_val : Continuous fun y : NNReal ↦ (y : ℝ)).measurable.const_mul
          (l : ℝ)).neg)
  -- Proof comment: rewrite the integral through the pushed-forward one-time marginal and then
  -- apply the kernel Laplace formula `hκ` to the row `κ t x`.
  calc
    ∫ ω, Real.exp (-((l : ℝ) * (Y t ω : ℝ))) ∂(P x : Measure Ω) =
        ∫ y, laplaceWeight y ∂((P x : Measure Ω).map (Y t)) := by
          symm
          simpa [laplaceWeight] using
            (MeasureTheory.integral_map
              (hY.measurable_process t).aemeasurable hlaplaceWeight_meas.aestronglyMeasurable)
    _ = ∫ y, laplaceWeight y ∂κ t x := by
          rw [hY.transition_eq x t]
    _ = cirLaplaceTransform 2 t x l := hκ.integral_exp x t l

namespace HasFellerBranchingLaplaceRows

variable {κ : NNReal → Kernel NNReal NNReal}

/-- The Feller branching Laplace formula at parameter zero implies that each kernel row is a
probability measure. -/
theorem isProbabilityMeasure (hκ : HasFellerBranchingLaplaceRows κ) (x t : NNReal) :
    IsProbabilityMeasure (κ t x) := by
  refine isProbabilityMeasure_iff_real.2 ?_
  simpa [integral_const] using hκ x t 0

/-- The time-zero row agrees with the Dirac law at the starting point,
so the zero-time kernel is `Kernel.id`. -/
theorem zero_eq_id
    (hκ : HasFellerBranchingLaplaceRows κ) :
    κ 0 = Kernel.id := by
  -- Proof comment: compare `κ 0 x` with `δ_x` by uniqueness for
  -- Laplace transforms of finite measures on `NNReal`.
  apply Kernel.ext
  intro x
  let μ : ProbabilityMeasure NNReal :=
    ⟨κ 0 x, hκ.isProbabilityMeasure x 0⟩
  have hfinite :
      μ.toFiniteMeasure = (diracProba x : ProbabilityMeasure NNReal).toFiniteMeasure := by
    refine (MeasureTheory.FiniteMeasure.ext_iff_laplaceTransform_eq _ _).2 ?_
    intro lam
    rw [MeasureTheory.FiniteMeasure.laplaceTransform_def,
      MeasureTheory.FiniteMeasure.laplaceTransform_def]
    -- Proof comment: the prescribed Laplace transform at time `0` is exactly the Laplace
    -- transform of the Dirac mass at `x`.
    calc
      ∫ y, Real.exp (-((lam : ℝ) * (y : ℝ))) ∂(μ : Measure NNReal) =
          Real.exp (-((lam : ℝ) * (x : ℝ)) / (((lam : ℝ) * (0 : ℝ)) + 1)) := by
            simpa [μ] using hκ x 0 lam
      _ = Real.exp (-((lam : ℝ) * (x : ℝ))) := by
            simp
      _ = ∫ y, Real.exp (-((lam : ℝ) * (y : ℝ)))
            ∂((diracProba x : ProbabilityMeasure NNReal) : Measure NNReal) := by
            simpa [MeasureTheory.diracProba] using
              (integral_dirac
                (f := fun y : NNReal ↦ Real.exp (-((lam : ℝ) * (y : ℝ)))) (a := x)).symm
  have hmeasure : κ 0 x = Measure.dirac x := by
    exact congrArg (fun ρ : FiniteMeasure NNReal ↦ (ρ : Measure NNReal)) hfinite
  simpa [Kernel.id_apply] using hmeasure

/-- The Laplace transform of the composed row `((κ t ∘ₖ κ s) x)` is the Feller branching
Laplace transform at time `s + t`. -/
theorem comp_integral_exp
    (hκ : HasFellerBranchingLaplaceRows κ) (x s t lam : NNReal) :
    ∫ z, Real.exp (-((lam : ℝ) * (z : ℝ))) ∂((κ t ∘ₖ κ s) x) =
      Real.exp (-((lam : ℝ) * (x : ℝ)) / (((lam : ℝ) * ((s + t : NNReal) : ℝ)) + 1)) := by
  let _ : IsMarkovKernel (κ s) :=
    ⟨fun y ↦ hκ.isProbabilityMeasure y s⟩
  let _ : IsMarkovKernel (κ t) :=
    ⟨fun y ↦ hκ.isProbabilityMeasure y t⟩
  let lam' : NNReal := Real.toNNReal ((lam : ℝ) / (((lam : ℝ) * (t : ℝ)) + 1))
  have hlam' : (lam' : ℝ) = (lam : ℝ) / (((lam : ℝ) * (t : ℝ)) + 1) := by
    have hlam'_nonneg : 0 ≤ (lam : ℝ) / (((lam : ℝ) * (t : ℝ)) + 1) := by
      positivity
    dsimp [lam']
    exact max_eq_left hlam'_nonneg
  have hIntegrable :
      Integrable (fun z : NNReal ↦ Real.exp (-((lam : ℝ) * (z : ℝ)))) ((κ t ∘ₖ κ s) x) := by
    -- Proof comment: the Laplace test function is measurable and bounded by `1`, while the
    -- composed row is a probability measure.
    refine Integrable.mono' (integrable_const (1 : ℝ)) ?_ ?_
    · have hmeas : Measurable (fun z : NNReal ↦ Real.exp (-((lam : ℝ) * (z : ℝ)))) := by
        fun_prop
      exact hmeas.aestronglyMeasurable
    · filter_upwards with z
      have hnonpos : -((lam : ℝ) * (z : ℝ)) ≤ 0 := by
        have hmul_nonneg : 0 ≤ (lam : ℝ) * (z : ℝ) := by
          positivity
        linarith
      have hle : Real.exp (-((lam : ℝ) * (z : ℝ))) ≤ 1 :=
        Real.exp_le_one_iff.mpr hnonpos
      simpa [Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le] using hle
  -- Proof comment: expand the kernel composition, apply the Laplace formula to the inner time
  -- `t`, then apply it again to the outer time `s` with the transformed parameter.
  calc
    ∫ z, Real.exp (-((lam : ℝ) * (z : ℝ))) ∂((κ t ∘ₖ κ s) x) =
        ∫ y, ∫ z, Real.exp (-((lam : ℝ) * (z : ℝ))) ∂κ t y ∂κ s x := by
          simpa using
            (ProbabilityTheory.Kernel.integral_comp
              (a := x) (κ := κ s) (η := κ t) hIntegrable)
    _ = ∫ y, Real.exp (-((lam : ℝ) * (y : ℝ)) / (((lam : ℝ) * (t : ℝ)) + 1)) ∂κ s x := by
          refine integral_congr_ae ?_
          exact Filter.Eventually.of_forall fun y ↦ hκ y t lam
    _ = ∫ y, Real.exp (-((lam' : ℝ) * (y : ℝ))) ∂κ s x := by
          refine integral_congr_ae ?_
          exact Filter.Eventually.of_forall fun y ↦ by
            rw [hlam']
            have hdenom : (((lam : ℝ) * (t : ℝ)) + 1) ≠ 0 := by
              positivity
            field_simp [hdenom] <;> ring
    _ = Real.exp (-((lam' : ℝ) * (x : ℝ)) / (((lam' : ℝ) * (s : ℝ)) + 1)) := by
          exact hκ x s lam'
    _ = Real.exp (-((lam : ℝ) * (x : ℝ)) / (((lam : ℝ) * ((s + t : NNReal) : ℝ)) + 1)) := by
          rw [hlam']
          congr 1
          have hdenom : (((lam : ℝ) * (t : ℝ)) + 1) ≠ 0 := by
            positivity
          have hstdenom :
              ((((lam : ℝ) / (((lam : ℝ) * (t : ℝ)) + 1)) * (s : ℝ)) + 1) ≠ 0 := by
            positivity
          rw [NNReal.coe_add]
          field_simp [hdenom, hstdenom] <;> ring

/-- The Feller branching Laplace transform identity for the composed row uniquely
identifies it with the row of `κ (s + t)`. -/
theorem comp_eq
    (hκ : HasFellerBranchingLaplaceRows κ) (s t : NNReal) :
    κ t ∘ₖ κ s = κ (s + t) := by
  let _ : IsMarkovKernel (κ s) :=
    ⟨fun y ↦ hκ.isProbabilityMeasure y s⟩
  let _ : IsMarkovKernel (κ t) :=
    ⟨fun y ↦ hκ.isProbabilityMeasure y t⟩
  apply Kernel.ext
  intro x
  let μ : ProbabilityMeasure NNReal := ⟨(κ t ∘ₖ κ s) x, inferInstance⟩
  let ν : ProbabilityMeasure NNReal :=
    ⟨κ (s + t) x, hκ.isProbabilityMeasure x (s + t)⟩
  have hfinite : μ.toFiniteMeasure = ν.toFiniteMeasure := by
    refine (MeasureTheory.FiniteMeasure.ext_iff_laplaceTransform_eq _ _).2 ?_
    intro lam
    rw [MeasureTheory.FiniteMeasure.laplaceTransform_def,
      MeasureTheory.FiniteMeasure.laplaceTransform_def]
    -- Proof comment: both finite measures have the same explicit Laplace transform, so the
    -- uniqueness of Laplace transforms identifies them.
    calc
      ∫ y, Real.exp (-((lam : ℝ) * (y : ℝ))) ∂(μ : Measure NNReal) =
          Real.exp (-((lam : ℝ) * (x : ℝ)) / (((lam : ℝ) * ((s + t : NNReal) : ℝ)) + 1)) := by
            simpa [μ] using hκ.comp_integral_exp x s t lam
      _ = ∫ y, Real.exp (-((lam : ℝ) * (y : ℝ))) ∂(ν : Measure NNReal) := by
            simpa [ν] using (hκ x (s + t) lam).symm
  exact congrArg (fun ρ : FiniteMeasure NNReal ↦ (ρ : Measure NNReal)) hfinite

/-- A family with the Feller branching Laplace formula is a Markov semigroup. Its rows have
mass one, its time-zero kernel is the identity, and its kernels compose by addition of times. -/
theorem isMarkovSemigroup (hκ : HasFellerBranchingLaplaceRows κ) :
    IsMarkovSemigroup κ where
  isMarkovKernel t := ⟨fun x ↦ hκ.isProbabilityMeasure x t⟩
  zero_eq := hκ.zero_eq_id
  comp_eq := hκ.comp_eq

/-- A kernel family with the Feller branching Laplace formula admits a time-homogeneous Markov
process realization in any sample-space universe, with its kernel rows as one-time marginals. -/
theorem exists_realization (hκ : HasFellerBranchingLaplaceRows κ) :
    ∃ (Ω : Type u), ∃ _ : MeasurableSpace Ω, ∃ Y : NNReal → Ω → NNReal,
      ∃ P : NNReal → ProbabilityMeasure Ω, IsMarkovProcessRealization κ P Y := by
  -- The realization producer uses a semigroup instance on the restricted time family.
  let _ : IsMarkovSemigroup (Kernel.restrictTime κ (⊤ : AddSubmonoid NNReal)) :=
    IsMarkovSemigroup.instRestrictTime κ ⊤ (hκ := hκ.isMarkovSemigroup)
  obtain ⟨Ω, mΩ, X, P, hX⟩ :=
    exists_markovProcessRealization_of_orderedDifferences
      (⊤ : AddSubmonoid NNReal) (Kernel.restrictTime κ ⊤)
      (fun {_ t} _ ↦ AddSubmonoid.mem_top _)
  -- Reindex by the canonical inclusion while retaining the starting laws.
  exact ⟨Ω, mΩ, _, P, hX.fullTime⟩

end HasFellerBranchingLaplaceRows

end ProbabilityTheory
