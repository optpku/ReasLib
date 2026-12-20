/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Probability.Process.Branching.Feller
public import Mathlib.Probability.Moments.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Analytic.Basic
import ReasLib.Probability.Moments.Laplace
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Tactic.GCongr
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Moments of Feller branching diffusions

Analyticity of the Feller branching Laplace transform at zero identifies the
raw moments with its signed derivatives. The mean equals the starting value,
and the module computes raw and central moments through order six. Applying
the fourth central moment to the transition kernel gives the fourth moment
of an increment between two times.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course* (2020), Chapter 21.
-/

public section

open Filter MeasureTheory
open scoped BigOperators ProbabilityTheory Topology ENNReal

namespace ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The explicit branching-diffusion Laplace transform is normalized to
`1` at the origin. -/
lemma fellerLaplaceTransform_zero (t x : NNReal) :
    cirLaplaceTransform 2 t x 0 = 1 := by
  -- Proof comment: substituting `λ = 0` kills the rational exponent, so the exponential becomes
  -- `exp 0`.
  simp [cirLaplaceTransform_gamma_two]

variable {κ : NNReal → Kernel NNReal NNReal}
variable {P : NNReal → ProbabilityMeasure Ω} {Y : NNReal → Ω → NNReal}

/-- On the positive half-line, the moment-generating function of `-Y t`
matches the explicit branching-diffusion Laplace transform. -/
lemma branchingDiffusion_mgf_neg_eq_explicit_of_pos
    (hY : IsMarkovProcessRealization κ P Y) (hκ : HasFellerBranchingLaplaceRows κ)
    {x t : NNReal} {r : ℝ} (hr : 0 < r) :
    mgf (fun ω ↦ -((Y t ω : ℝ))) (P x : Measure Ω) r =
      cirLaplaceTransform 2 t x r := by
  let l : NNReal := ⟨r, hr.le⟩
  -- Proof comment: a positive real Laplace parameter is an `NNReal`, so the mgf of `-Y t`
  -- becomes the already-proved one-time Laplace-transform identity.
  calc
    mgf (fun ω ↦ -((Y t ω : ℝ))) (P x : Measure Ω) r =
        ∫ ω, Real.exp (-((l : ℝ) * (Y t ω : ℝ))) ∂(P x : Measure Ω) := by
          change mgf (fun ω ↦ -((Y t ω : ℝ))) (P x : Measure Ω) r =
            ∫ ω, Real.exp (-(r * (Y t ω : ℝ))) ∂(P x : Measure Ω)
          simp [ProbabilityTheory.mgf]
    _ = cirLaplaceTransform 2 t x l :=
      hY.toKernelTransitions.fellerLaplaceTransform hκ x t l
    _ = cirLaplaceTransform 2 t x r := rfl

/-- The explicit branching-diffusion Laplace transform is analytic at the
origin. -/
lemma fellerLaplaceTransform_analyticAt_zero (t x : NNReal) :
    AnalyticAt ℝ (cirLaplaceTransform 2 t x) 0 := by
  -- Proof comment: the exponent is a quotient of affine maps whose denominator equals `1` at the
  -- origin, so the exponential composition is analytic there.
  have hnum : AnalyticAt ℝ (fun l : ℝ ↦ (x : ℝ) * l) 0 := by
    fun_prop
  have hden : AnalyticAt ℝ (fun l : ℝ ↦ l * (t : ℝ) + 1) 0 := by
    fun_prop
  have hfrac : AnalyticAt ℝ (fun l : ℝ ↦ ((x : ℝ) * l) / (l * (t : ℝ) + 1)) 0 := by
    refine hnum.div hden ?_
    norm_num
  rw [show cirLaplaceTransform 2 t x =
    (fun l : ℝ ↦ Real.exp (-((x : ℝ) * l / (l * (t : ℝ) + 1)))) from
      funext (cirLaplaceTransform_gamma_two t x)]
  simpa using! hfrac.neg.rexp'

/-- The explicit branching-diffusion Laplace transform has derivative
`-x` at `0`. -/
lemma fellerLaplaceTransform_hasDerivAt_zero (t x : NNReal) :
    HasDerivAt (cirLaplaceTransform 2 t x) (-(x : ℝ)) 0 := by
  -- Proof comment: differentiate the affine numerator and denominator, use the quotient rule at
  -- the point where the denominator is `1`, and then apply the exponential chain rule.
  have hnum : HasDerivAt (fun l : ℝ ↦ (x : ℝ) * l) (x : ℝ) 0 := by
    simpa [mul_comm] using (hasDerivAt_id (0 : ℝ)).const_mul (x : ℝ)
  have hden : HasDerivAt (fun l : ℝ ↦ l * (t : ℝ) + 1) (t : ℝ) 0 := by
    simpa [mul_comm] using ((hasDerivAt_id (0 : ℝ)).mul_const (t : ℝ)).add_const (1 : ℝ)
  have hfrac : HasDerivAt (fun l : ℝ ↦ ((x : ℝ) * l) / (l * (t : ℝ) + 1)) (x : ℝ) 0 := by
    simpa using!
      (hnum.div hden (by norm_num : (fun l : ℝ ↦ l * (t : ℝ) + 1) 0 ≠ 0))
  have hexp :
      HasDerivAt
        (fun l : ℝ ↦ Real.exp (-(((x : ℝ) * l) / (l * (t : ℝ) + 1))))
        (Real.exp 0 * (-(x : ℝ))) 0 := by
    simpa using hfrac.neg.exp
  rw [show cirLaplaceTransform 2 t x =
    (fun l : ℝ ↦ Real.exp (-((x : ℝ) * l / (l * (t : ℝ) + 1)))) from
      funext (cirLaplaceTransform_gamma_two t x)]
  simpa using! hexp

/-- The signed first iterated derivative of the explicit branching
diffusion Laplace transform at the origin is the initial state `x`. -/
lemma fellerLaplaceTransform_signedIteratedDerivAtZero_one (t x : NNReal) :
    (-1 : ℝ) ^ 1 * iteratedDeriv 1 (cirLaplaceTransform 2 t x) 0 = x := by
  -- Proof comment: rewrite the first iterated derivative as the ordinary derivative and negate the
  -- derivative identity from the previous lemma.
  rw [iteratedDeriv_one]
  simpa using congrArg Neg.neg (fellerLaplaceTransform_hasDerivAt_zero t x).deriv

/-- For a realized Feller branching diffusion, every natural power of the real coordinate
is integrable, and its moment is the corresponding signed derivative of the Laplace transform. -/
private theorem branchingDiffusion_integrable_pow_and_moment_eq
    (hY : IsMarkovProcessRealization κ P Y) (hκ : HasFellerBranchingLaplaceRows κ)
    {x t : NNReal} (k : ℕ) :
    Integrable (fun ω ↦ (Y t ω : ℝ) ^ k) (P x : Measure Ω) ∧
      moment (fun ω ↦ (Y t ω : ℝ)) k (P x : Measure Ω) =
        (-1 : ℝ) ^ k * iteratedDeriv k (cirLaplaceTransform 2 t x) 0 := by
  have hmeas : Measurable (fun ω ↦ (Y t ω : ℝ)) :=
    measurable_subtype_coe.comp (hY.measurable_process t)
  exact integrable_pow_and_moment_eq_of_analytic_laplace_model
    (fun ω ↦ (Y t ω : ℝ)) (cirLaplaceTransform 2 t x) hmeas.aemeasurable
    (Eventually.of_forall fun ω ↦ (Y t ω).2)
    (fellerLaplaceTransform_analyticAt_zero t x)
    (fun _ hr ↦ branchingDiffusion_mgf_neg_eq_explicit_of_pos hY hκ hr) k

/-- Every natural power of the real coordinate of a realized Feller branching diffusion at a
fixed time is integrable under each starting law. -/
theorem branchingDiffusion_integrable_pow
    (hY : IsMarkovProcessRealization κ P Y) (hκ : HasFellerBranchingLaplaceRows κ)
    (x t : NNReal) (k : ℕ) :
    Integrable (fun ω ↦ (Y t ω : ℝ) ^ k) (P x : Measure Ω) :=
  (branchingDiffusion_integrable_pow_and_moment_eq hY hκ k).1

-- Proof sketch: identify the Laplace transform of `Y t` with
-- `cirLaplaceTransform 2 t x`, differentiate the identity `k` times at `λ = 0`,
-- and use the standard relation between derivatives of `λ ↦ E_x[exp (-λ Y_t)]` and moments.
/-- For a realized Feller branching diffusion, the `k`th marginal moment at time `t`
is `(-1)^k` times the `k`th derivative of the Laplace transform at zero. -/
theorem branchingDiffusion_moment_eq_neg_one_pow_iteratedDeriv
    (hY : IsMarkovProcessRealization κ P Y) (hκ : HasFellerBranchingLaplaceRows κ)
    {x t : NNReal} (k : ℕ) :
    moment (fun ω ↦ (Y t ω : ℝ)) k (P x : Measure Ω) =
      (-1 : ℝ) ^ k * iteratedDeriv k (cirLaplaceTransform 2 t x) 0 :=
  (branchingDiffusion_integrable_pow_and_moment_eq hY hκ k).2

-- Proof sketch: specialize
-- `branchingDiffusion_moment_eq_neg_one_pow_iteratedDeriv` to `k = 1` and evaluate the first
-- derivative of `λ ↦ exp (-x λ / (1 + t λ))` at `0`.
/-- The first moment of the branching diffusion remains equal to the
initial state `x`. -/
theorem branchingDiffusion_first_moment
    (hY : IsMarkovProcessRealization κ P Y) (hκ : HasFellerBranchingLaplaceRows κ)
    {x t : NNReal} :
    moment (fun ω ↦ (Y t ω : ℝ)) 1 (P x : Measure Ω) = x := by
  -- Proof comment: specialize the signed-derivative moment identity to `k = 1` and evaluate the
  -- first signed derivative of the explicit Laplace transform at `0`.
  calc
    moment (fun ω ↦ (Y t ω : ℝ)) 1 (P x : Measure Ω) =
        (-1 : ℝ) ^ 1 * iteratedDeriv 1 (cirLaplaceTransform 2 t x) 0 := by
          simpa using branchingDiffusion_moment_eq_neg_one_pow_iteratedDeriv hY hκ 1
    _ = x := fellerLaplaceTransform_signedIteratedDerivAtZero_one t x

/-- The branching-diffusion kernel preserves the linear observable
`y ↦ (y : ℝ)` in expectation. -/
lemma branchingDiffusionKernelIntegral_id
    (hY : IsMarkovProcessRealization κ P Y) (hκ : HasFellerBranchingLaplaceRows κ)
    (u z : NNReal) :
    ∫ y, (y : ℝ) ∂κ u z = z := by
  have h_integral_realization :
      ∫ ω, (Y u ω : ℝ) ∂(P z : Measure Ω) = ∫ y, (y : ℝ) ∂κ u z := by
    -- Proof comment: the realized one-time marginal at time `u` is exactly the kernel row
    -- `κ u z`, so the linear observable can be pushed through the map identity.
    calc
      ∫ ω, (Y u ω : ℝ) ∂(P z : Measure Ω) =
          ∫ y, (y : ℝ) ∂((P z : Measure Ω).map (Y u)) := by
            symm
            rw [MeasureTheory.integral_map (hY.measurable_process u).aemeasurable (by fun_prop)]
      _ = ∫ y, (y : ℝ) ∂κ u z := by
            rw [hY.transition_eq z u]
  -- Proof comment: transport the kernel-row integral back to the realized process using the
  -- one-time marginal law, rewrite that integral as the first moment, and then apply the
  -- signed-derivative first-moment computation.
  calc
    ∫ y, (y : ℝ) ∂κ u z =
        ∫ ω, (Y u ω : ℝ) ∂(P z : Measure Ω) := by
          exact h_integral_realization.symm
    _ = z := by
          have h_first : moment (fun ω ↦ (Y u ω : ℝ)) 1 (P z : Measure Ω) = z :=
            branchingDiffusion_first_moment hY hκ
          simpa [moment_one] using h_first

/-- Every fixed-time branching-diffusion coordinate is integrable under
the start law `P x`. -/
lemma branchingDiffusion_integrable
    (hY : IsMarkovProcessRealization κ P Y) (hκ : HasFellerBranchingLaplaceRows κ)
    (x t : NNReal) :
    Integrable (fun ω ↦ (Y t ω : ℝ)) (P x : Measure Ω) := by
  simpa only [pow_one] using branchingDiffusion_integrable_pow hY hκ x t 1

/-- Near `0`, the linear denominator `1 + t l` stays away from `0`. -/
private lemma branchingDiffusionLaplaceTransform_denominator_ne_zero_nhds_zero (t : NNReal) :
    ∀ᶠ l : ℝ in 𝓝 (0 : ℝ), (t : ℝ) * l + 1 ≠ 0 := by
  have hcont : ContinuousAt (fun l : ℝ ↦ (t : ℝ) * l + 1) 0 := by
    fun_prop
  have hzero : (t : ℝ) * (0 : ℝ) + 1 ≠ 0 := by
    norm_num
  exact hcont.eventually_ne hzero

/-- Away from the pole of `1 + t l`, the explicit Laplace transform has
the weighted derivative shape `F' = -x (1 + t l)⁻² F`. -/
private lemma branchingDiffusionLaplaceTransform_hasDerivAt_weighted
    (t x : NNReal) {l : ℝ} (hden : (t : ℝ) * l + 1 ≠ 0) :
    HasDerivAt (cirLaplaceTransform 2 t x)
      ((-(x : ℝ)) *
        ((((t : ℝ) * l + 1)⁻¹)^2 * cirLaplaceTransform 2 t x l)) l := by
  have hnum : HasDerivAt (fun u : ℝ ↦ (x : ℝ) * u) (x : ℝ) l := by
    simpa [mul_comm] using (hasDerivAt_id l).const_mul (x : ℝ)
  have hden' : HasDerivAt (fun u : ℝ ↦ (t : ℝ) * u + 1) (t : ℝ) l := by
    simpa [mul_comm] using ((hasDerivAt_id l).const_mul (t : ℝ)).add_const (1 : ℝ)
  have hfrac :
      HasDerivAt (fun u : ℝ ↦ ((x : ℝ) * u) / ((t : ℝ) * u + 1))
        ((x : ℝ) * (((t : ℝ) * l + 1)⁻¹)^2) l := by
    have hvalue :
        ((x : ℝ) * ((t : ℝ) * l + 1) - (x : ℝ) * l * (t : ℝ)) /
            ((t : ℝ) * l + 1) ^ 2 = (x : ℝ) * (((t : ℝ) * l + 1)⁻¹)^2 := by
      field_simp [hden]
      ring
    rw [← hvalue]
    exact hnum.div hden' hden
  have hexp :
      HasDerivAt
        (fun u : ℝ ↦ Real.exp (-(((x : ℝ) * u) / ((t : ℝ) * u + 1))))
        (Real.exp (-(((x : ℝ) * l) / ((t : ℝ) * l + 1))) *
          ((-(x : ℝ)) * (((t : ℝ) * l + 1)⁻¹)^2)) l := by
    simpa using hfrac.neg.exp
  -- Proof comment: after the quotient-rule calculation for the exponent, the chain rule only
  -- leaves a commutative-ring normalization.
  convert hexp using 1
  · funext u
    simp [cirLaplaceTransform_gamma_two, mul_comm]
  · simp [cirLaplaceTransform_gamma_two, mul_assoc, mul_comm]

/-- The inverse linear factor `l ↦ (1 + t l)⁻¹` is smooth at `0`. -/
private lemma branchingDiffusion_inverseLinear_contDiffAt_zero
    (t : NNReal) (k : ℕ) :
    ContDiffAt ℝ k (fun l : ℝ ↦ ((t : ℝ) * l + 1)⁻¹) 0 := by
  have hlin : ContDiffAt ℝ k (fun l : ℝ ↦ (t : ℝ) * l + 1) 0 := by
    fun_prop
  simpa using! hlin.inv (by norm_num : (fun l : ℝ ↦ (t : ℝ) * l + 1) 0 ≠ 0)

/-- Near `0`, the derivative of the explicit Laplace transform agrees
with the normalized weighted product form used for the raw-moment recursion. -/
private lemma branchingDiffusionLaplaceTransform_deriv_eq_nhds_zero (t x : NNReal) :
    deriv (cirLaplaceTransform 2 t x) =ᶠ[𝓝 (0 : ℝ)]
      fun l ↦
        (-(x : ℝ)) *
          (((((t : ℝ) * l + 1)⁻¹)^2) * cirLaplaceTransform 2 t x l) := by
  -- Proof comment: the denominator side condition is automatic on a neighborhood of `0`, so the
  -- pointwise derivative identity can be read off from `HasDerivAt`.
  filter_upwards [branchingDiffusionLaplaceTransform_denominator_ne_zero_nhds_zero t] with l hden
  exact (branchingDiffusionLaplaceTransform_hasDerivAt_weighted t x hden).deriv

/-- Near `0`, the inverse linear factor differentiates to the inverse
square factor scaled by `-t`. -/
private lemma branchingDiffusion_inverseLinear_deriv_eq_nhds_zero (t : NNReal) :
    deriv (fun l : ℝ ↦ ((t : ℝ) * l + 1)⁻¹) =ᶠ[𝓝 (0 : ℝ)]
      fun l ↦ (-(t : ℝ)) * (((t : ℝ) * l + 1)⁻¹)^2 := by
  -- Proof comment: the affine denominator stays nonzero near `0`, so the derivative is the
  -- standard inverse-function derivative on that neighborhood.
  filter_upwards [branchingDiffusionLaplaceTransform_denominator_ne_zero_nhds_zero t] with l hden
  have hlin : HasDerivAt (fun u : ℝ ↦ (t : ℝ) * u + 1) (t : ℝ) l := by
    simpa [mul_comm] using ((hasDerivAt_id l).const_mul (t : ℝ)).add_const (1 : ℝ)
  simpa [div_eq_mul_inv, pow_two, mul_assoc, mul_left_comm, mul_comm] using! (hlin.inv hden).deriv

/-- The signed derivatives at `0` of the inverse linear factor
`l ↦ (1 + t l)⁻¹` are `k! t^k`. -/
private lemma branchingDiffusion_inverseLinear_signedIteratedDerivAtZero
    (t : NNReal) (k : ℕ) :
    (-1 : ℝ) ^ k * iteratedDeriv k (fun l : ℝ ↦ ((t : ℝ) * l + 1)⁻¹) 0 =
      (k.factorial : ℝ) * (t : ℝ) ^ k := by
  -- Proof comment: rewrite `iteratedDeriv` as `deriv^[k]`, evaluate the closed formula for the
  -- affine inverse at `0`, and then collapse the two sign factors algebraically.
  rw [iteratedDeriv_eq_iterate]
  have h := congrArg (fun g : ℝ → ℝ ↦ g 0) (iter_deriv_inv_linear k (t : ℝ) (1 : ℝ))
  simp only [mul_zero] at h
  norm_num at h
  rw [h]
  have hsign : (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := by
    rw [← pow_add]
    simp
  calc
    (-1 : ℝ) ^ k * (((-1 : ℝ) ^ k * (k.factorial : ℝ)) * (t : ℝ) ^ k) =
        (((-1 : ℝ) ^ k * (-1 : ℝ) ^ k) * (k.factorial : ℝ)) * (t : ℝ) ^ k := by
          ring
    _ = (k.factorial : ℝ) * (t : ℝ) ^ k := by
          rw [hsign]
          ring

/-- The signed derivatives at `0` of `l ↦ (1 + t l)⁻²` are
`(k + 1)! t^k`. -/
private lemma branchingDiffusion_inverseSquare_signedIteratedDerivAtZero
    (t : NNReal) (k : ℕ) :
    (-1 : ℝ) ^ k * iteratedDeriv k (fun l : ℝ ↦ (((t : ℝ) * l + 1)⁻¹)^2) 0 =
      (((k + 1).factorial : ℝ) * (t : ℝ) ^ k) := by
  by_cases ht : t = 0
  · subst ht
    cases k with
    | zero =>
        -- Proof comment: at `t = 0`, the inverse-square factor is the constant function `1`.
        simp
    | succ k =>
        -- Proof comment: every positive-order iterated derivative of the constant function `1`
        -- vanishes.
        rw [iteratedDeriv_succ']
        simp
  · have hderivEq :
      iteratedDeriv k (deriv (fun l : ℝ ↦ ((t : ℝ) * l + 1)⁻¹)) 0 =
        iteratedDeriv k (fun l : ℝ ↦ (-(t : ℝ)) * (((t : ℝ) * l + 1)⁻¹)^2) 0 := by
      exact
        Filter.EventuallyEq.iteratedDeriv_eq k
          (branchingDiffusion_inverseLinear_deriv_eq_nhds_zero t)
    have hk1 := branchingDiffusion_inverseLinear_signedIteratedDerivAtZero t (k + 1)
    rw [iteratedDeriv_succ', hderivEq, iteratedDeriv_const_mul_field] at hk1
    have hk1' :
        (t : ℝ) *
            (((-1 : ℝ) ^ k) *
              iteratedDeriv k (fun l : ℝ ↦ (((t : ℝ) * l + 1)⁻¹)^2) 0) =
          (((k + 1).factorial : ℝ) * (t : ℝ) ^ (k + 1)) := by
      simpa [pow_succ, mul_assoc, mul_left_comm, mul_comm] using hk1
    have hk1'' :
        (t : ℝ) *
            (((-1 : ℝ) ^ k) *
              iteratedDeriv k (fun l : ℝ ↦ (((t : ℝ) * l + 1)⁻¹)^2) 0) =
          (t : ℝ) * ((((k + 1).factorial : ℝ) * (t : ℝ) ^ k)) := by
      calc
        (t : ℝ) *
            (((-1 : ℝ) ^ k) *
              iteratedDeriv k (fun l : ℝ ↦ (((t : ℝ) * l + 1)⁻¹)^2) 0) =
            (((k + 1).factorial : ℝ) * (t : ℝ) ^ (k + 1)) := hk1'
        _ = (t : ℝ) * ((((k + 1).factorial : ℝ) * (t : ℝ) ^ k)) := by
            rw [pow_succ']
            ring
    have ht0 : (t : ℝ) ≠ 0 := by
      exact_mod_cast ht
    exact mul_left_cancel₀ ht0 hk1''

/-- The signed derivatives of the explicit Laplace transform satisfy the
Leibniz recursion coming from `F' = -x (1 + t l)⁻² F`. -/
private lemma branchingDiffusionLaplaceTransform_signedIteratedDerivAtZero_succ
    (t x : NNReal) (k : ℕ) :
    (-1 : ℝ) ^ (k + 1) * iteratedDeriv (k + 1) (cirLaplaceTransform 2 t x) 0 =
      (x : ℝ) *
        (Finset.sum (Finset.range (k + 1)) fun i ↦
          (k.choose i : ℝ) *
            ((((i + 1).factorial : ℝ) * (t : ℝ) ^ i) *
              (((-1 : ℝ) ^ (k - i)) *
                iteratedDeriv (k - i) (cirLaplaceTransform 2 t x) 0))) := by
  let G : ℝ → ℝ := fun l ↦ (((t : ℝ) * l + 1)⁻¹)^2
  let F : ℝ → ℝ := cirLaplaceTransform 2 t x
  have hcontG : ContDiffAt ℝ k G 0 := by
    -- Proof comment: the inverse linear factor is smooth at `0`, and squaring preserves that
    -- regularity.
    simpa [G] using (branchingDiffusion_inverseLinear_contDiffAt_zero t k).pow 2
  have hcontF : ContDiffAt ℝ k F 0 := by
    -- Proof comment: the explicit Laplace transform is analytic at the origin.
    simpa [F] using (fellerLaplaceTransform_analyticAt_zero t x).contDiffAt
  have hderivEq :
      iteratedDeriv k (deriv F) 0 =
        iteratedDeriv k (fun l ↦ (-(x : ℝ)) * (G l * F l)) 0 := by
    -- Proof comment: near `0`, the derivative has the stable normal form `-x * G * F`, so their
    -- `k`th iterated derivatives at `0` coincide.
    exact
      Filter.EventuallyEq.iteratedDeriv_eq k <|
        by
          simpa [F, G, mul_assoc, mul_left_comm, mul_comm] using
            branchingDiffusionLaplaceTransform_deriv_eq_nhds_zero t x
  have hsignNeg : (-1 : ℝ) ^ (k + 1) * (-(1 : ℝ)) = (-1 : ℝ) ^ k := by
    rw [show (-(1 : ℝ)) = (-1 : ℝ) by norm_num]
    rw [show k + 1 = k + 1 by omega, pow_add]
    norm_num
  have hsum :
      (-1 : ℝ) ^ k *
          Finset.sum (Finset.range (k + 1)) (fun i ↦
            (k.choose i : ℝ) * iteratedDeriv i G 0 * iteratedDeriv (k - i) F 0) =
        Finset.sum (Finset.range (k + 1)) (fun i ↦
          (k.choose i : ℝ) *
            ((((i + 1).factorial : ℝ) * (t : ℝ) ^ i) *
              (((-1 : ℝ) ^ (k - i)) * iteratedDeriv (k - i) F 0))) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro i hi
    have hi_le : i ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    have hpow : (-1 : ℝ) ^ k = (-1 : ℝ) ^ i * (-1 : ℝ) ^ (k - i) := by
      rw [← pow_add]
      congr 1
      symm
      exact Nat.add_sub_of_le hi_le
    -- Proof comment: split the global sign into the inverse-square part and the remaining
    -- transform part, then substitute the inverse-square closed formula.
    calc
      (-1 : ℝ) ^ k * ((k.choose i : ℝ) * iteratedDeriv i G 0 * iteratedDeriv (k - i) F 0) =
          (k.choose i : ℝ) *
            ((((-1 : ℝ) ^ i) * iteratedDeriv i G 0) *
              (((-1 : ℝ) ^ (k - i)) * iteratedDeriv (k - i) F 0)) := by
            rw [hpow]
            ring
      _ = (k.choose i : ℝ) *
            ((((i + 1).factorial : ℝ) * (t : ℝ) ^ i) *
              (((-1 : ℝ) ^ (k - i)) * iteratedDeriv (k - i) F 0)) := by
            rw [branchingDiffusion_inverseSquare_signedIteratedDerivAtZero t i]
  calc
    (-1 : ℝ) ^ (k + 1) * iteratedDeriv (k + 1) F 0 =
        (-1 : ℝ) ^ (k + 1) * iteratedDeriv k (deriv F) 0 := by
          rw [iteratedDeriv_succ']
    _ =
        (-1 : ℝ) ^ (k + 1) * iteratedDeriv k (fun l ↦ (-(x : ℝ)) * (G l * F l)) 0 := by
          rw [hderivEq]
    _ =
        (-1 : ℝ) ^ (k + 1) *
          ((-(x : ℝ)) *
            Finset.sum (Finset.range (k + 1)) (fun i ↦
              (k.choose i : ℝ) * iteratedDeriv i G 0 * iteratedDeriv (k - i) F 0)) := by
          rw [iteratedDeriv_const_mul_field, iteratedDeriv_fun_mul hcontG hcontF]
    _ =
        (x : ℝ) *
          (((-1 : ℝ) ^ k) *
            Finset.sum (Finset.range (k + 1)) (fun i ↦
              (k.choose i : ℝ) * iteratedDeriv i G 0 * iteratedDeriv (k - i) F 0)) := by
          rw [show (-(x : ℝ)) = (-(1 : ℝ)) * (x : ℝ) by ring]
          calc
            (-1 : ℝ) ^ (k + 1) *
                ((-(1 : ℝ)) * (x : ℝ) *
                  Finset.sum (Finset.range (k + 1)) (fun i ↦
                    (k.choose i : ℝ) * iteratedDeriv i G 0 * iteratedDeriv (k - i) F 0)) =
                (((-1 : ℝ) ^ (k + 1) * (-(1 : ℝ))) * (x : ℝ)) *
                  Finset.sum (Finset.range (k + 1)) (fun i ↦
                    (k.choose i : ℝ) * iteratedDeriv i G 0 * iteratedDeriv (k - i) F 0) := by
                      ring
            _ = (((-1 : ℝ) ^ k) * (x : ℝ)) *
                  Finset.sum (Finset.range (k + 1)) (fun i ↦
                    (k.choose i : ℝ) * iteratedDeriv i G 0 * iteratedDeriv (k - i) F 0) := by
                      rw [hsignNeg]
            _ = (x : ℝ) *
                  (((-1 : ℝ) ^ k) *
                    Finset.sum (Finset.range (k + 1)) (fun i ↦
                      (k.choose i : ℝ) * iteratedDeriv i G 0 * iteratedDeriv (k - i) F 0)) := by
                      ring
    _ =
        (x : ℝ) *
          (Finset.sum (Finset.range (k + 1)) fun i ↦
            (k.choose i : ℝ) *
              ((((i + 1).factorial : ℝ) * (t : ℝ) ^ i) *
                (((-1 : ℝ) ^ (k - i)) * iteratedDeriv (k - i) F 0))) := by
          rw [hsum]

/-- The signed second derivative of the explicit Laplace transform at `0`
is `2xt + x²`. -/
private lemma branchingDiffusionLaplaceTransform_signedIteratedDerivAtZero_two
    (t x : NNReal) :
    (-1 : ℝ) ^ 2 * iteratedDeriv 2 (cirLaplaceTransform 2 t x) 0 =
      2 * (x : ℝ) * (t : ℝ) + (x : ℝ) ^ 2 := by
  have hrec := by
    simpa [Finset.sum_range_succ, fellerLaplaceTransform_zero] using
      (branchingDiffusionLaplaceTransform_signedIteratedDerivAtZero_succ t x 1)
  -- Proof comment: expand the concrete two-term Leibniz sum and rewrite the zeroth and first
  -- signed derivatives by the previously established identities.
  rw [(fellerLaplaceTransform_hasDerivAt_zero t x).deriv] at hrec
  ring_nf at hrec ⊢
  exact hrec

/-- The signed third derivative of the explicit Laplace transform at `0`
is `6xt² + 6x²t + x³`. -/
private lemma branchingDiffusionLaplaceTransform_signedIteratedDerivAtZero_three
    (t x : NNReal) :
    (-1 : ℝ) ^ 3 * iteratedDeriv 3 (cirLaplaceTransform 2 t x) 0 =
      6 * (x : ℝ) * (t : ℝ) ^ 2 + 6 * (x : ℝ) ^ 2 * (t : ℝ) + (x : ℝ) ^ 3 := by
  have hrec := by
    simpa [Finset.sum_range_succ, fellerLaplaceTransform_zero] using
      (branchingDiffusionLaplaceTransform_signedIteratedDerivAtZero_succ t x 2)
  -- Proof comment: the order-three case is the `k = 2` concrete recurrence with the known
  -- derivatives of orders at most two substituted in.
  have h2raw :
      iteratedDeriv 2 (cirLaplaceTransform 2 t x) 0 =
        2 * (x : ℝ) * (t : ℝ) + (x : ℝ) ^ 2 := by
    simpa using branchingDiffusionLaplaceTransform_signedIteratedDerivAtZero_two t x
  rw [(fellerLaplaceTransform_hasDerivAt_zero t x).deriv, h2raw] at hrec
  ring_nf at hrec ⊢
  exact hrec

/-- The signed fourth derivative of the explicit Laplace transform at `0`
is the textbook fourth raw-moment polynomial. -/
private lemma branchingDiffusionLaplaceTransform_signedIteratedDerivAtZero_four
    (t x : NNReal) :
    (-1 : ℝ) ^ 4 * iteratedDeriv 4 (cirLaplaceTransform 2 t x) 0 =
      24 * (x : ℝ) * (t : ℝ) ^ 3 + 36 * (x : ℝ) ^ 2 * (t : ℝ) ^ 2 +
        12 * (x : ℝ) ^ 3 * (t : ℝ) + (x : ℝ) ^ 4 := by
  have hrec := by
    simpa [Finset.sum_range_succ, fellerLaplaceTransform_zero] using
      (branchingDiffusionLaplaceTransform_signedIteratedDerivAtZero_succ t x 3)
  -- Proof comment: expand the four Leibniz terms and use the already-closed formulas up to order
  -- three.
  have h2raw :
      iteratedDeriv 2 (cirLaplaceTransform 2 t x) 0 =
        2 * (x : ℝ) * (t : ℝ) + (x : ℝ) ^ 2 := by
    simpa using branchingDiffusionLaplaceTransform_signedIteratedDerivAtZero_two t x
  rw [(fellerLaplaceTransform_hasDerivAt_zero t x).deriv, h2raw,
    branchingDiffusionLaplaceTransform_signedIteratedDerivAtZero_three t x] at hrec
  ring_nf at hrec ⊢
  exact hrec

/-- The signed fifth derivative of the explicit Laplace transform at `0`
is the textbook fifth raw-moment polynomial. -/
private lemma branchingDiffusionLaplaceTransform_signedIteratedDerivAtZero_five
    (t x : NNReal) :
    (-1 : ℝ) ^ 5 * iteratedDeriv 5 (cirLaplaceTransform 2 t x) 0 =
      120 * (x : ℝ) * (t : ℝ) ^ 4 + 240 * (x : ℝ) ^ 2 * (t : ℝ) ^ 3 +
        120 * (x : ℝ) ^ 3 * (t : ℝ) ^ 2 + 20 * (x : ℝ) ^ 4 * (t : ℝ) +
        (x : ℝ) ^ 5 := by
  have hrec := by
    simpa [Finset.sum_range_succ, fellerLaplaceTransform_zero] using
      (branchingDiffusionLaplaceTransform_signedIteratedDerivAtZero_succ t x 4)
  -- Proof comment: after the finite Leibniz expansion at `k = 4`, only the already-established
  -- signed derivatives of orders at most four remain.
  have h2raw :
      iteratedDeriv 2 (cirLaplaceTransform 2 t x) 0 =
        2 * (x : ℝ) * (t : ℝ) + (x : ℝ) ^ 2 := by
    simpa using branchingDiffusionLaplaceTransform_signedIteratedDerivAtZero_two t x
  rw [(fellerLaplaceTransform_hasDerivAt_zero t x).deriv, h2raw,
    branchingDiffusionLaplaceTransform_signedIteratedDerivAtZero_three t x,
    branchingDiffusionLaplaceTransform_signedIteratedDerivAtZero_four t x] at hrec
  ring_nf at hrec ⊢
  norm_num [Nat.choose] at hrec
  ring_nf at hrec
  exact hrec

/-- The signed sixth derivative of the explicit Laplace transform at `0`
is the textbook sixth raw-moment polynomial. -/
private lemma branchingDiffusionLaplaceTransform_signedIteratedDerivAtZero_six
    (t x : NNReal) :
    (-1 : ℝ) ^ 6 * iteratedDeriv 6 (cirLaplaceTransform 2 t x) 0 =
      720 * (x : ℝ) * (t : ℝ) ^ 5 + 1800 * (x : ℝ) ^ 2 * (t : ℝ) ^ 4 +
        1200 * (x : ℝ) ^ 3 * (t : ℝ) ^ 3 + 300 * (x : ℝ) ^ 4 * (t : ℝ) ^ 2 +
        30 * (x : ℝ) ^ 5 * (t : ℝ) + (x : ℝ) ^ 6 := by
  have hrec := by
    simpa [Finset.sum_range_succ, fellerLaplaceTransform_zero] using
      (branchingDiffusionLaplaceTransform_signedIteratedDerivAtZero_succ t x 5)
  -- Proof comment: the sixth-order identity is the last concrete recurrence, simplified after
  -- rewriting all lower-order signed derivatives.
  have h2raw :
      iteratedDeriv 2 (cirLaplaceTransform 2 t x) 0 =
        2 * (x : ℝ) * (t : ℝ) + (x : ℝ) ^ 2 := by
    simpa using branchingDiffusionLaplaceTransform_signedIteratedDerivAtZero_two t x
  rw [(fellerLaplaceTransform_hasDerivAt_zero t x).deriv, h2raw,
    branchingDiffusionLaplaceTransform_signedIteratedDerivAtZero_three t x,
    branchingDiffusionLaplaceTransform_signedIteratedDerivAtZero_four t x,
    branchingDiffusionLaplaceTransform_signedIteratedDerivAtZero_five t x] at hrec
  ring_nf at hrec ⊢
  norm_num [Nat.choose] at hrec
  ring_nf at hrec
  exact hrec

-- Proof sketch: differentiate the Laplace transform twice at `0`, or specialize the general
-- moment formula with `k = 2` and simplify the resulting polynomial.
/-- The second moment of the branching diffusion is `2xt + x²`. -/
theorem branchingDiffusion_second_moment
    (hY : IsMarkovProcessRealization κ P Y) (hκ : HasFellerBranchingLaplaceRows κ)
    {x t : NNReal} :
    moment (fun ω ↦ (Y t ω : ℝ)) 2 (P x : Measure Ω) =
      2 * (x : ℝ) * (t : ℝ) + (x : ℝ) ^ 2 := by
  -- Proof comment: transport the second raw moment to the signed second derivative of the
  -- explicit Laplace transform and then insert its closed form at `0`.
  calc
    moment (fun ω ↦ (Y t ω : ℝ)) 2 (P x : Measure Ω) =
        (-1 : ℝ) ^ 2 * iteratedDeriv 2 (cirLaplaceTransform 2 t x) 0 := by
          simpa using branchingDiffusion_moment_eq_neg_one_pow_iteratedDeriv hY hκ 2
    _ = 2 * (x : ℝ) * (t : ℝ) + (x : ℝ) ^ 2 :=
          branchingDiffusionLaplaceTransform_signedIteratedDerivAtZero_two t x

-- Proof sketch: differentiate the Laplace transform three times at `0` and simplify the
-- coefficient expansion.
/-- The third moment of the branching diffusion is
`6xt² + 6x²t + x³`. -/
theorem branchingDiffusion_third_moment
    (hY : IsMarkovProcessRealization κ P Y) (hκ : HasFellerBranchingLaplaceRows κ)
    {x t : NNReal} :
    moment (fun ω ↦ (Y t ω : ℝ)) 3 (P x : Measure Ω) =
      6 * (x : ℝ) * (t : ℝ) ^ 2 + 6 * (x : ℝ) ^ 2 * (t : ℝ) + (x : ℝ) ^ 3 := by
  -- Proof comment: clause (1) reduces the third raw moment to the third signed derivative of the
  -- explicit Laplace transform.
  calc
    moment (fun ω ↦ (Y t ω : ℝ)) 3 (P x : Measure Ω) =
        (-1 : ℝ) ^ 3 * iteratedDeriv 3 (cirLaplaceTransform 2 t x) 0 := by
          simpa using branchingDiffusion_moment_eq_neg_one_pow_iteratedDeriv hY hκ 3
    _ = 6 * (x : ℝ) * (t : ℝ) ^ 2 + 6 * (x : ℝ) ^ 2 * (t : ℝ) + (x : ℝ) ^ 3 :=
          branchingDiffusionLaplaceTransform_signedIteratedDerivAtZero_three t x

-- Proof sketch: differentiate the Laplace transform four times at `0` and collect the resulting
-- polynomial coefficients.
/-- The fourth moment of the branching diffusion is
`24xt³ + 36x²t² + 12x³t + x⁴`. -/
theorem branchingDiffusion_fourth_moment
    (hY : IsMarkovProcessRealization κ P Y) (hκ : HasFellerBranchingLaplaceRows κ)
    {x t : NNReal} :
    moment (fun ω ↦ (Y t ω : ℝ)) 4 (P x : Measure Ω) =
      24 * (x : ℝ) * (t : ℝ) ^ 3 + 36 * (x : ℝ) ^ 2 * (t : ℝ) ^ 2 +
        12 * (x : ℝ) ^ 3 * (t : ℝ) + (x : ℝ) ^ 4 := by
  -- Proof comment: the fourth raw moment is the fourth signed derivative of the explicit
  -- Laplace transform at `0`.
  calc
    moment (fun ω ↦ (Y t ω : ℝ)) 4 (P x : Measure Ω) =
        (-1 : ℝ) ^ 4 * iteratedDeriv 4 (cirLaplaceTransform 2 t x) 0 := by
          simpa using branchingDiffusion_moment_eq_neg_one_pow_iteratedDeriv hY hκ 4
    _ = 24 * (x : ℝ) * (t : ℝ) ^ 3 + 36 * (x : ℝ) ^ 2 * (t : ℝ) ^ 2 +
          12 * (x : ℝ) ^ 3 * (t : ℝ) + (x : ℝ) ^ 4 :=
          branchingDiffusionLaplaceTransform_signedIteratedDerivAtZero_four t x

-- Proof sketch: differentiate the Laplace transform five times at `0` and simplify the resulting
-- coefficients.
/-- The fifth moment of the branching diffusion is
`120xt⁴ + 240x²t³ + 120x³t² + 20x⁴t + x⁵`. -/
theorem branchingDiffusion_fifth_moment
    (hY : IsMarkovProcessRealization κ P Y) (hκ : HasFellerBranchingLaplaceRows κ)
    {x t : NNReal} :
    moment (fun ω ↦ (Y t ω : ℝ)) 5 (P x : Measure Ω) =
      120 * (x : ℝ) * (t : ℝ) ^ 4 + 240 * (x : ℝ) ^ 2 * (t : ℝ) ^ 3 +
        120 * (x : ℝ) ^ 3 * (t : ℝ) ^ 2 + 20 * (x : ℝ) ^ 4 * (t : ℝ) +
        (x : ℝ) ^ 5 := by
  -- Proof comment: clause (1) converts the fifth raw moment to the fifth signed derivative of the
  -- Laplace transform, which was computed recursively above.
  calc
    moment (fun ω ↦ (Y t ω : ℝ)) 5 (P x : Measure Ω) =
        (-1 : ℝ) ^ 5 * iteratedDeriv 5 (cirLaplaceTransform 2 t x) 0 := by
          simpa using branchingDiffusion_moment_eq_neg_one_pow_iteratedDeriv hY hκ 5
    _ = 120 * (x : ℝ) * (t : ℝ) ^ 4 + 240 * (x : ℝ) ^ 2 * (t : ℝ) ^ 3 +
          120 * (x : ℝ) ^ 3 * (t : ℝ) ^ 2 + 20 * (x : ℝ) ^ 4 * (t : ℝ) +
          (x : ℝ) ^ 5 :=
          branchingDiffusionLaplaceTransform_signedIteratedDerivAtZero_five t x

-- Proof sketch: differentiate the Laplace transform six times at `0` and collect the polynomial
-- coefficients of the resulting expression.
/-- The sixth moment of the branching diffusion is
`720xt⁵ + 1800x²t⁴ + 1200x³t³ + 300x⁴t² + 30x⁵t + x⁶`. -/
theorem branchingDiffusion_sixth_moment
    (hY : IsMarkovProcessRealization κ P Y) (hκ : HasFellerBranchingLaplaceRows κ)
    {x t : NNReal} :
    moment (fun ω ↦ (Y t ω : ℝ)) 6 (P x : Measure Ω) =
      720 * (x : ℝ) * (t : ℝ) ^ 5 + 1800 * (x : ℝ) ^ 2 * (t : ℝ) ^ 4 +
        1200 * (x : ℝ) ^ 3 * (t : ℝ) ^ 3 + 300 * (x : ℝ) ^ 4 * (t : ℝ) ^ 2 +
        30 * (x : ℝ) ^ 5 * (t : ℝ) + (x : ℝ) ^ 6 := by
  -- Proof comment: the sixth raw moment is the sixth signed derivative value of the explicit
  -- Laplace transform at the origin.
  calc
    moment (fun ω ↦ (Y t ω : ℝ)) 6 (P x : Measure Ω) =
        (-1 : ℝ) ^ 6 * iteratedDeriv 6 (cirLaplaceTransform 2 t x) 0 := by
          simpa using branchingDiffusion_moment_eq_neg_one_pow_iteratedDeriv hY hκ 6
    _ = 720 * (x : ℝ) * (t : ℝ) ^ 5 + 1800 * (x : ℝ) ^ 2 * (t : ℝ) ^ 4 +
          1200 * (x : ℝ) ^ 3 * (t : ℝ) ^ 3 + 300 * (x : ℝ) ^ 4 * (t : ℝ) ^ 2 +
          30 * (x : ℝ) ^ 5 * (t : ℝ) + (x : ℝ) ^ 6 :=
          branchingDiffusionLaplaceTransform_signedIteratedDerivAtZero_six t x

/-- If the branching diffusion starts from `0`, every later coordinate
vanishes almost surely. -/
private lemma branchingDiffusion_ae_eq_zero_of_zero_start
    (hY : IsMarkovProcessRealization κ P Y) (hκ : HasFellerBranchingLaplaceRows κ)
    (t : NNReal) :
    (fun ω ↦ (Y t ω : ℝ)) =ᵐ[(P 0 : Measure Ω)] fun _ ↦ 0 := by
  let μ : Measure Ω := (P 0 : Measure Ω)
  let X : Ω → ℝ := fun ω ↦ (Y t ω : ℝ)
  have h_int : Integrable X μ := by
    simpa [X, μ] using branchingDiffusion_integrable hY hκ 0 t
  have h_nonneg : 0 ≤ᵐ[μ] X := Eventually.of_forall fun _ ↦ by
    positivity
  have h_zero_int : ∫ ω, X ω ∂μ = 0 := by
    have h_first : moment X 1 μ = 0 := by
      simpa [X, μ] using (branchingDiffusion_first_moment hY hκ (x := 0) (t := t))
    simpa [moment_one] using h_first
  exact (integral_eq_zero_iff_of_nonneg_ae h_nonneg h_int).1 h_zero_int

/-- The sixth power of the branching-diffusion coordinate is integrable. -/
private lemma branchingDiffusion_integrable_pow_six
    (hY : IsMarkovProcessRealization κ P Y) (hκ : HasFellerBranchingLaplaceRows κ)
    (x t : NNReal) :
    Integrable (fun ω ↦ (Y t ω : ℝ) ^ 6) (P x : Measure Ω) := by
  exact branchingDiffusion_integrable_pow hY hκ x t 6

/-- Every power of the branching-diffusion coordinate up to degree `6`
is integrable. -/
private lemma branchingDiffusion_integrable_pow_le_six
    (hY : IsMarkovProcessRealization κ P Y) (hκ : HasFellerBranchingLaplaceRows κ)
    (x t : NNReal) {p : ℕ} (_hp : p ≤ 6) :
    Integrable (fun ω ↦ (Y t ω : ℝ) ^ p) (P x : Measure Ω) := by
  exact branchingDiffusion_integrable_pow hY hκ x t p

-- Proof sketch: use the first-moment identity to rewrite the second central moment around the
-- mean `x`, expand `centralMoment`, and simplify with the explicit raw second moment formula.
/-- The second centered moment of the branching diffusion is `2xt`. -/
theorem branchingDiffusion_second_centralMoment
    (hY : IsMarkovProcessRealization κ P Y) (hκ : HasFellerBranchingLaplaceRows κ)
    {x t : NNReal} :
    centralMoment (fun ω ↦ (Y t ω : ℝ)) 2 (P x : Measure Ω) =
      2 * (x : ℝ) * (t : ℝ) := by
  let μ : Measure Ω := (P x : Measure Ω)
  let X : Ω → ℝ := fun ω ↦ (Y t ω : ℝ)
  have hmean : ∫ ω, X ω ∂μ = x := by
    -- Proof comment: the center in `centralMoment` is the first raw moment, and that mean is
    -- exactly `x`.
    simpa [X, μ, moment_one] using
      (branchingDiffusion_first_moment hY hκ (x := x) (t := t))
  have hX : Integrable X μ := by
    simpa [X, μ] using branchingDiffusion_integrable hY hκ x t
  have hX2 : Integrable (fun ω ↦ X ω ^ 2) μ := by
    simpa [X, μ] using
      branchingDiffusion_integrable_pow_le_six hY hκ x t (p := 2) (by norm_num)
  have h1 : moment X 1 μ = x := by
    simpa [X, μ] using (branchingDiffusion_first_moment hY hκ (x := x) (t := t))
  have h2 : moment X 2 μ = 2 * (x : ℝ) * (t : ℝ) + (x : ℝ) ^ 2 := by
    simpa [X, μ] using (branchingDiffusion_second_moment hY hκ (x := x) (t := t))
  have hInt2 : ∫ ω, X ω ^ 2 ∂μ = 2 * (x : ℝ) * (t : ℝ) + (x : ℝ) ^ 2 := by
    simpa [moment_def] using h2
  rw [ProbabilityTheory.centralMoment, hmean]
  change ∫ ω, (X ω - x) ^ 2 ∂μ = 2 * (x : ℝ) * (t : ℝ)
  rw [show (fun ω ↦ (X ω - x) ^ 2) =
      fun ω ↦ X ω ^ 2 - (2 * (x : ℝ)) * X ω + (x : ℝ) ^ 2 by
    funext ω
    ring]
  -- Proof comment: expand the square, integrate termwise, and substitute the first two raw
  -- moments.
  have hA : Integrable (fun ω ↦ X ω ^ 2 - (2 * (x : ℝ)) * X ω) μ := by
    exact hX2.sub (hX.const_mul _)
  rw [integral_add hA (integrable_const _)]
  rw [integral_sub hX2 (hX.const_mul _)]
  simp_rw [integral_const_mul]
  rw [integral_const]
  rw [hInt2, hmean]
  simp [μ]
  ring

-- Proof sketch: expand the third centered moment in terms of the raw moments, then substitute the
-- first and third moment formulas and simplify.
/-- The third centered moment of the branching diffusion is `6xt²`. -/
theorem branchingDiffusion_third_centralMoment
    (hY : IsMarkovProcessRealization κ P Y) (hκ : HasFellerBranchingLaplaceRows κ)
    {x t : NNReal} :
    centralMoment (fun ω ↦ (Y t ω : ℝ)) 3 (P x : Measure Ω) =
      6 * (x : ℝ) * (t : ℝ) ^ 2 := by
  let μ : Measure Ω := (P x : Measure Ω)
  let X : Ω → ℝ := fun ω ↦ (Y t ω : ℝ)
  have hmean : ∫ ω, X ω ∂μ = x := by
    -- Proof comment: rewrite the center in the cubic moment by the already-known first moment.
    simpa [X, μ, moment_one] using
      (branchingDiffusion_first_moment hY hκ (x := x) (t := t))
  have hX : Integrable X μ := by
    simpa [X, μ] using branchingDiffusion_integrable hY hκ x t
  have hX2 : Integrable (fun ω ↦ X ω ^ 2) μ := by
    simpa [X, μ] using
      branchingDiffusion_integrable_pow_le_six hY hκ x t (p := 2) (by norm_num)
  have hX3 : Integrable (fun ω ↦ X ω ^ 3) μ := by
    simpa [X, μ] using
      branchingDiffusion_integrable_pow_le_six hY hκ x t (p := 3) (by norm_num)
  have h1 : moment X 1 μ = x := by
    simpa [X, μ] using (branchingDiffusion_first_moment hY hκ (x := x) (t := t))
  have h2 : moment X 2 μ = 2 * (x : ℝ) * (t : ℝ) + (x : ℝ) ^ 2 := by
    simpa [X, μ] using (branchingDiffusion_second_moment hY hκ (x := x) (t := t))
  have h3 :
      moment X 3 μ =
        6 * (x : ℝ) * (t : ℝ) ^ 2 + 6 * (x : ℝ) ^ 2 * (t : ℝ) + (x : ℝ) ^ 3 := by
    simpa [X, μ] using (branchingDiffusion_third_moment hY hκ (x := x) (t := t))
  have hInt2 : ∫ ω, X ω ^ 2 ∂μ = 2 * (x : ℝ) * (t : ℝ) + (x : ℝ) ^ 2 := by
    simpa [moment_def] using h2
  have hInt3 :
      ∫ ω, X ω ^ 3 ∂μ =
        6 * (x : ℝ) * (t : ℝ) ^ 2 + 6 * (x : ℝ) ^ 2 * (t : ℝ) + (x : ℝ) ^ 3 := by
    simpa [moment_def] using h3
  rw [ProbabilityTheory.centralMoment, hmean]
  change ∫ ω, (X ω - x) ^ 3 ∂μ = 6 * (x : ℝ) * (t : ℝ) ^ 2
  rw [show (fun ω ↦ (X ω - x) ^ 3) =
      fun ω ↦
        (X ω ^ 3 - (3 * (x : ℝ)) * X ω ^ 2) +
          ((3 * (x : ℝ) ^ 2) * X ω - (x : ℝ) ^ 3) by
    funext ω
    ring]
  -- Proof comment: the cubic expansion leaves only raw moments of orders one through three.
  have hA : Integrable (fun ω ↦ X ω ^ 3 - (3 * (x : ℝ)) * X ω ^ 2) μ := by
    exact hX3.sub (hX2.const_mul _)
  have hB : Integrable (fun ω ↦ (3 * (x : ℝ) ^ 2) * X ω - (x : ℝ) ^ 3) μ := by
    exact (hX.const_mul _).sub (integrable_const _)
  rw [integral_add hA hB]
  rw [integral_sub hX3 (hX2.const_mul _)]
  rw [integral_sub (hX.const_mul _) (integrable_const _)]
  simp_rw [integral_const_mul]
  rw [integral_const]
  rw [hInt3, hInt2, hmean]
  simp [μ]
  ring

-- Proof sketch: expand the fourth centered moment via the binomial formula, substitute the raw
-- moment identities, and collect coefficients.
/-- The fourth centered moment of the branching diffusion is
`24xt³ + 12x²t²`. -/
theorem branchingDiffusion_fourth_centralMoment
    (hY : IsMarkovProcessRealization κ P Y) (hκ : HasFellerBranchingLaplaceRows κ)
    {x t : NNReal} :
    centralMoment (fun ω ↦ (Y t ω : ℝ)) 4 (P x : Measure Ω) =
      24 * (x : ℝ) * (t : ℝ) ^ 3 + 12 * (x : ℝ) ^ 2 * (t : ℝ) ^ 2 := by
  let μ : Measure Ω := (P x : Measure Ω)
  let X : Ω → ℝ := fun ω ↦ (Y t ω : ℝ)
  have hmean : ∫ ω, X ω ∂μ = x := by
    -- Proof comment: fix the center at `x` before expanding the quartic.
    simpa [X, μ, moment_one] using
      (branchingDiffusion_first_moment hY hκ (x := x) (t := t))
  have hX : Integrable X μ := by
    simpa [X, μ] using branchingDiffusion_integrable hY hκ x t
  have hX2 : Integrable (fun ω ↦ X ω ^ 2) μ := by
    simpa [X, μ] using
      branchingDiffusion_integrable_pow_le_six hY hκ x t (p := 2) (by norm_num)
  have hX3 : Integrable (fun ω ↦ X ω ^ 3) μ := by
    simpa [X, μ] using
      branchingDiffusion_integrable_pow_le_six hY hκ x t (p := 3) (by norm_num)
  have hX4 : Integrable (fun ω ↦ X ω ^ 4) μ := by
    simpa [X, μ] using
      branchingDiffusion_integrable_pow_le_six hY hκ x t (p := 4) (by norm_num)
  have h1 : moment X 1 μ = x := by
    simpa [X, μ] using (branchingDiffusion_first_moment hY hκ (x := x) (t := t))
  have h2 : moment X 2 μ = 2 * (x : ℝ) * (t : ℝ) + (x : ℝ) ^ 2 := by
    simpa [X, μ] using (branchingDiffusion_second_moment hY hκ (x := x) (t := t))
  have h3 :
      moment X 3 μ =
        6 * (x : ℝ) * (t : ℝ) ^ 2 + 6 * (x : ℝ) ^ 2 * (t : ℝ) + (x : ℝ) ^ 3 := by
    simpa [X, μ] using (branchingDiffusion_third_moment hY hκ (x := x) (t := t))
  have h4 :
      moment X 4 μ =
        24 * (x : ℝ) * (t : ℝ) ^ 3 + 36 * (x : ℝ) ^ 2 * (t : ℝ) ^ 2 +
          12 * (x : ℝ) ^ 3 * (t : ℝ) + (x : ℝ) ^ 4 := by
    simpa [X, μ] using (branchingDiffusion_fourth_moment hY hκ (x := x) (t := t))
  have hInt2 : ∫ ω, X ω ^ 2 ∂μ = 2 * (x : ℝ) * (t : ℝ) + (x : ℝ) ^ 2 := by
    simpa [moment_def] using h2
  have hInt3 :
      ∫ ω, X ω ^ 3 ∂μ =
        6 * (x : ℝ) * (t : ℝ) ^ 2 + 6 * (x : ℝ) ^ 2 * (t : ℝ) + (x : ℝ) ^ 3 := by
    simpa [moment_def] using h3
  have hInt4 :
      ∫ ω, X ω ^ 4 ∂μ =
        24 * (x : ℝ) * (t : ℝ) ^ 3 + 36 * (x : ℝ) ^ 2 * (t : ℝ) ^ 2 +
          12 * (x : ℝ) ^ 3 * (t : ℝ) + (x : ℝ) ^ 4 := by
    simpa [moment_def] using h4
  rw [ProbabilityTheory.centralMoment, hmean]
  change
    ∫ ω, (X ω - x) ^ 4 ∂μ = 24 * (x : ℝ) * (t : ℝ) ^ 3 + 12 * (x : ℝ) ^ 2 * (t : ℝ) ^ 2
  rw [show (fun ω ↦ (X ω - x) ^ 4) =
      fun ω ↦
        ((X ω ^ 4 - (4 * (x : ℝ)) * X ω ^ 3) +
            ((6 * (x : ℝ) ^ 2) * X ω ^ 2 - (4 * (x : ℝ) ^ 3) * X ω)) +
          (x : ℝ) ^ 4 by
    funext ω
    ring]
  -- Proof comment: integrate the quartic expansion termwise, then substitute the closed raw
  -- moment formulas.
  have hA : Integrable (fun ω ↦ X ω ^ 4 - (4 * (x : ℝ)) * X ω ^ 3) μ := by
    exact hX4.sub (hX3.const_mul _)
  have hB : Integrable (fun ω ↦ (6 * (x : ℝ) ^ 2) * X ω ^ 2 - (4 * (x : ℝ) ^ 3) * X ω) μ := by
    exact (hX2.const_mul _).sub (hX.const_mul _)
  have hAB :
      Integrable
        (fun ω ↦
          (X ω ^ 4 - (4 * (x : ℝ)) * X ω ^ 3) +
            ((6 * (x : ℝ) ^ 2) * X ω ^ 2 - (4 * (x : ℝ) ^ 3) * X ω)) μ := by
    exact hA.add hB
  rw [integral_add hAB (integrable_const _)]
  rw [integral_add hA hB]
  rw [integral_sub hX4 (hX3.const_mul _)]
  rw [integral_sub (hX2.const_mul _) (hX.const_mul _)]
  simp_rw [integral_const_mul]
  rw [integral_const]
  rw [hInt4, hInt3, hInt2, hmean]
  simp [μ]
  ring

-- Proof sketch: express the fifth centered moment in terms of raw moments, then substitute the
-- formulas up to order five and simplify.
/-- The fifth centered moment of the branching diffusion is
`120xt⁴ + 120x²t³`. -/
theorem branchingDiffusion_fifth_centralMoment
    (hY : IsMarkovProcessRealization κ P Y) (hκ : HasFellerBranchingLaplaceRows κ)
    {x t : NNReal} :
    centralMoment (fun ω ↦ (Y t ω : ℝ)) 5 (P x : Measure Ω) =
      120 * (x : ℝ) * (t : ℝ) ^ 4 + 120 * (x : ℝ) ^ 2 * (t : ℝ) ^ 3 := by
  let μ : Measure Ω := (P x : Measure Ω)
  let X : Ω → ℝ := fun ω ↦ (Y t ω : ℝ)
  have hmean : ∫ ω, X ω ∂μ = x := by
    -- Proof comment: center the quintic expansion at the deterministic mean `x`.
    simpa [X, μ, moment_one] using
      (branchingDiffusion_first_moment hY hκ (x := x) (t := t))
  have hX : Integrable X μ := by
    simpa [X, μ] using branchingDiffusion_integrable hY hκ x t
  have hX2 : Integrable (fun ω ↦ X ω ^ 2) μ := by
    simpa [X, μ] using
      branchingDiffusion_integrable_pow_le_six hY hκ x t (p := 2) (by norm_num)
  have hX3 : Integrable (fun ω ↦ X ω ^ 3) μ := by
    simpa [X, μ] using
      branchingDiffusion_integrable_pow_le_six hY hκ x t (p := 3) (by norm_num)
  have hX4 : Integrable (fun ω ↦ X ω ^ 4) μ := by
    simpa [X, μ] using
      branchingDiffusion_integrable_pow_le_six hY hκ x t (p := 4) (by norm_num)
  have hX5 : Integrable (fun ω ↦ X ω ^ 5) μ := by
    simpa [X, μ] using
      branchingDiffusion_integrable_pow_le_six hY hκ x t (p := 5) (by norm_num)
  have h1 : moment X 1 μ = x := by
    simpa [X, μ] using (branchingDiffusion_first_moment hY hκ (x := x) (t := t))
  have h2 : moment X 2 μ = 2 * (x : ℝ) * (t : ℝ) + (x : ℝ) ^ 2 := by
    simpa [X, μ] using (branchingDiffusion_second_moment hY hκ (x := x) (t := t))
  have h3 :
      moment X 3 μ =
        6 * (x : ℝ) * (t : ℝ) ^ 2 + 6 * (x : ℝ) ^ 2 * (t : ℝ) + (x : ℝ) ^ 3 := by
    simpa [X, μ] using (branchingDiffusion_third_moment hY hκ (x := x) (t := t))
  have h4 :
      moment X 4 μ =
        24 * (x : ℝ) * (t : ℝ) ^ 3 + 36 * (x : ℝ) ^ 2 * (t : ℝ) ^ 2 +
          12 * (x : ℝ) ^ 3 * (t : ℝ) + (x : ℝ) ^ 4 := by
    simpa [X, μ] using (branchingDiffusion_fourth_moment hY hκ (x := x) (t := t))
  have h5 :
      moment X 5 μ =
        120 * (x : ℝ) * (t : ℝ) ^ 4 + 240 * (x : ℝ) ^ 2 * (t : ℝ) ^ 3 +
          120 * (x : ℝ) ^ 3 * (t : ℝ) ^ 2 + 20 * (x : ℝ) ^ 4 * (t : ℝ) +
          (x : ℝ) ^ 5 := by
    simpa [X, μ] using (branchingDiffusion_fifth_moment hY hκ (x := x) (t := t))
  have hInt2 : ∫ ω, X ω ^ 2 ∂μ = 2 * (x : ℝ) * (t : ℝ) + (x : ℝ) ^ 2 := by
    simpa [moment_def] using h2
  have hInt3 :
      ∫ ω, X ω ^ 3 ∂μ =
        6 * (x : ℝ) * (t : ℝ) ^ 2 + 6 * (x : ℝ) ^ 2 * (t : ℝ) + (x : ℝ) ^ 3 := by
    simpa [moment_def] using h3
  have hInt4 :
      ∫ ω, X ω ^ 4 ∂μ =
        24 * (x : ℝ) * (t : ℝ) ^ 3 + 36 * (x : ℝ) ^ 2 * (t : ℝ) ^ 2 +
          12 * (x : ℝ) ^ 3 * (t : ℝ) + (x : ℝ) ^ 4 := by
    simpa [moment_def] using h4
  have hInt5 :
      ∫ ω, X ω ^ 5 ∂μ =
        120 * (x : ℝ) * (t : ℝ) ^ 4 + 240 * (x : ℝ) ^ 2 * (t : ℝ) ^ 3 +
          120 * (x : ℝ) ^ 3 * (t : ℝ) ^ 2 + 20 * (x : ℝ) ^ 4 * (t : ℝ) +
          (x : ℝ) ^ 5 := by
    simpa [moment_def] using h5
  rw [ProbabilityTheory.centralMoment, hmean]
  change
    ∫ ω, (X ω - x) ^ 5 ∂μ = 120 * (x : ℝ) * (t : ℝ) ^ 4 + 120 * (x : ℝ) ^ 2 * (t : ℝ) ^ 3
  rw [show (fun ω ↦ (X ω - x) ^ 5) =
      fun ω ↦
        ((X ω ^ 5 - (5 * (x : ℝ)) * X ω ^ 4) +
            ((10 * (x : ℝ) ^ 2) * X ω ^ 3 - (10 * (x : ℝ) ^ 3) * X ω ^ 2)) +
          ((5 * (x : ℝ) ^ 4) * X ω - (x : ℝ) ^ 5) by
    funext ω
    ring]
  -- Proof comment: the quintic centered moment is a linear combination of raw moments of orders
  -- one through five.
  have hA : Integrable (fun ω ↦ X ω ^ 5 - (5 * (x : ℝ)) * X ω ^ 4) μ := by
    exact hX5.sub (hX4.const_mul _)
  have hB :
      Integrable (fun ω ↦ (10 * (x : ℝ) ^ 2) * X ω ^ 3 - (10 * (x : ℝ) ^ 3) * X ω ^ 2) μ := by
    exact (hX3.const_mul _).sub (hX2.const_mul _)
  have hC : Integrable (fun ω ↦ (5 * (x : ℝ) ^ 4) * X ω - (x : ℝ) ^ 5) μ := by
    exact (hX.const_mul _).sub (integrable_const _)
  have hAB :
      Integrable
        (fun ω ↦
          (X ω ^ 5 - (5 * (x : ℝ)) * X ω ^ 4) +
            ((10 * (x : ℝ) ^ 2) * X ω ^ 3 - (10 * (x : ℝ) ^ 3) * X ω ^ 2)) μ := by
    exact hA.add hB
  rw [integral_add hAB hC]
  rw [integral_add hA hB]
  rw [integral_sub hX5 (hX4.const_mul _)]
  rw [integral_sub (hX3.const_mul _) (hX2.const_mul _)]
  rw [integral_sub (hX.const_mul _) (integrable_const _)]
  simp_rw [integral_const_mul]
  rw [integral_const]
  rw [hInt5, hInt4, hInt3, hInt2, hmean]
  simp [μ]
  ring

-- Proof sketch: expand the sixth centered moment, substitute the raw moments through order six,
-- and collect the remaining polynomial terms.
/-- The sixth centered moment of the branching diffusion is
`720xt⁵ + 1080x²t⁴ + 120x³t³`. -/
theorem branchingDiffusion_sixth_centralMoment
    (hY : IsMarkovProcessRealization κ P Y) (hκ : HasFellerBranchingLaplaceRows κ)
    {x t : NNReal} :
    centralMoment (fun ω ↦ (Y t ω : ℝ)) 6 (P x : Measure Ω) =
      720 * (x : ℝ) * (t : ℝ) ^ 5 + 1080 * (x : ℝ) ^ 2 * (t : ℝ) ^ 4 +
        120 * (x : ℝ) ^ 3 * (t : ℝ) ^ 3 := by
  let μ : Measure Ω := (P x : Measure Ω)
  let X : Ω → ℝ := fun ω ↦ (Y t ω : ℝ)
  have hmean : ∫ ω, X ω ∂μ = x := by
    -- Proof comment: replace the centralizing expectation by `x` before expanding the sixth
    -- power.
    simpa [X, μ, moment_one] using
      (branchingDiffusion_first_moment hY hκ (x := x) (t := t))
  have hX : Integrable X μ := by
    simpa [X, μ] using branchingDiffusion_integrable hY hκ x t
  have hX2 : Integrable (fun ω ↦ X ω ^ 2) μ := by
    simpa [X, μ] using
      branchingDiffusion_integrable_pow_le_six hY hκ x t (p := 2) (by norm_num)
  have hX3 : Integrable (fun ω ↦ X ω ^ 3) μ := by
    simpa [X, μ] using
      branchingDiffusion_integrable_pow_le_six hY hκ x t (p := 3) (by norm_num)
  have hX4 : Integrable (fun ω ↦ X ω ^ 4) μ := by
    simpa [X, μ] using
      branchingDiffusion_integrable_pow_le_six hY hκ x t (p := 4) (by norm_num)
  have hX5 : Integrable (fun ω ↦ X ω ^ 5) μ := by
    simpa [X, μ] using
      branchingDiffusion_integrable_pow_le_six hY hκ x t (p := 5) (by norm_num)
  have hX6 : Integrable (fun ω ↦ X ω ^ 6) μ := by
    simpa [X, μ] using
      branchingDiffusion_integrable_pow_le_six hY hκ x t (p := 6) (by norm_num)
  have h1 : moment X 1 μ = x := by
    simpa [X, μ] using (branchingDiffusion_first_moment hY hκ (x := x) (t := t))
  have h2 : moment X 2 μ = 2 * (x : ℝ) * (t : ℝ) + (x : ℝ) ^ 2 := by
    simpa [X, μ] using (branchingDiffusion_second_moment hY hκ (x := x) (t := t))
  have h3 :
      moment X 3 μ =
        6 * (x : ℝ) * (t : ℝ) ^ 2 + 6 * (x : ℝ) ^ 2 * (t : ℝ) + (x : ℝ) ^ 3 := by
    simpa [X, μ] using (branchingDiffusion_third_moment hY hκ (x := x) (t := t))
  have h4 :
      moment X 4 μ =
        24 * (x : ℝ) * (t : ℝ) ^ 3 + 36 * (x : ℝ) ^ 2 * (t : ℝ) ^ 2 +
          12 * (x : ℝ) ^ 3 * (t : ℝ) + (x : ℝ) ^ 4 := by
    simpa [X, μ] using (branchingDiffusion_fourth_moment hY hκ (x := x) (t := t))
  have h5 :
      moment X 5 μ =
        120 * (x : ℝ) * (t : ℝ) ^ 4 + 240 * (x : ℝ) ^ 2 * (t : ℝ) ^ 3 +
          120 * (x : ℝ) ^ 3 * (t : ℝ) ^ 2 + 20 * (x : ℝ) ^ 4 * (t : ℝ) +
          (x : ℝ) ^ 5 := by
    simpa [X, μ] using (branchingDiffusion_fifth_moment hY hκ (x := x) (t := t))
  have h6 :
      moment X 6 μ =
        720 * (x : ℝ) * (t : ℝ) ^ 5 + 1800 * (x : ℝ) ^ 2 * (t : ℝ) ^ 4 +
          1200 * (x : ℝ) ^ 3 * (t : ℝ) ^ 3 + 300 * (x : ℝ) ^ 4 * (t : ℝ) ^ 2 +
          30 * (x : ℝ) ^ 5 * (t : ℝ) + (x : ℝ) ^ 6 := by
    simpa [X, μ] using (branchingDiffusion_sixth_moment hY hκ (x := x) (t := t))
  have hInt2 : ∫ ω, X ω ^ 2 ∂μ = 2 * (x : ℝ) * (t : ℝ) + (x : ℝ) ^ 2 := by
    simpa [moment_def] using h2
  have hInt3 :
      ∫ ω, X ω ^ 3 ∂μ =
        6 * (x : ℝ) * (t : ℝ) ^ 2 + 6 * (x : ℝ) ^ 2 * (t : ℝ) + (x : ℝ) ^ 3 := by
    simpa [moment_def] using h3
  have hInt4 :
      ∫ ω, X ω ^ 4 ∂μ =
        24 * (x : ℝ) * (t : ℝ) ^ 3 + 36 * (x : ℝ) ^ 2 * (t : ℝ) ^ 2 +
          12 * (x : ℝ) ^ 3 * (t : ℝ) + (x : ℝ) ^ 4 := by
    simpa [moment_def] using h4
  have hInt5 :
      ∫ ω, X ω ^ 5 ∂μ =
        120 * (x : ℝ) * (t : ℝ) ^ 4 + 240 * (x : ℝ) ^ 2 * (t : ℝ) ^ 3 +
          120 * (x : ℝ) ^ 3 * (t : ℝ) ^ 2 + 20 * (x : ℝ) ^ 4 * (t : ℝ) +
          (x : ℝ) ^ 5 := by
    simpa [moment_def] using h5
  have hInt6 :
      ∫ ω, X ω ^ 6 ∂μ =
        720 * (x : ℝ) * (t : ℝ) ^ 5 + 1800 * (x : ℝ) ^ 2 * (t : ℝ) ^ 4 +
          1200 * (x : ℝ) ^ 3 * (t : ℝ) ^ 3 + 300 * (x : ℝ) ^ 4 * (t : ℝ) ^ 2 +
          30 * (x : ℝ) ^ 5 * (t : ℝ) + (x : ℝ) ^ 6 := by
    simpa [moment_def] using h6
  rw [ProbabilityTheory.centralMoment, hmean]
  change
    ∫ ω, (X ω - x) ^ 6 ∂μ =
      720 * (x : ℝ) * (t : ℝ) ^ 5 + 1080 * (x : ℝ) ^ 2 * (t : ℝ) ^ 4 +
        120 * (x : ℝ) ^ 3 * (t : ℝ) ^ 3
  rw [show (fun ω ↦ (X ω - x) ^ 6) =
      fun ω ↦
        ((X ω ^ 6 - (6 * (x : ℝ)) * X ω ^ 5) +
            ((15 * (x : ℝ) ^ 2) * X ω ^ 4 - (20 * (x : ℝ) ^ 3) * X ω ^ 3)) +
          (((15 * (x : ℝ) ^ 4) * X ω ^ 2 - (6 * (x : ℝ) ^ 5) * X ω) + (x : ℝ) ^ 6) by
    funext ω
    ring]
  -- Proof comment: the sextic centered moment collapses to the first six raw moments after the
  -- binomial expansion.
  have hA : Integrable (fun ω ↦ X ω ^ 6 - (6 * (x : ℝ)) * X ω ^ 5) μ := by
    exact hX6.sub (hX5.const_mul _)
  have hB :
      Integrable (fun ω ↦ (15 * (x : ℝ) ^ 2) * X ω ^ 4 - (20 * (x : ℝ) ^ 3) * X ω ^ 3) μ := by
    exact (hX4.const_mul _).sub (hX3.const_mul _)
  have hC : Integrable (fun ω ↦ (15 * (x : ℝ) ^ 4) * X ω ^ 2 - (6 * (x : ℝ) ^ 5) * X ω) μ := by
    exact (hX2.const_mul _).sub (hX.const_mul _)
  have hAB :
      Integrable
        (fun ω ↦
          (X ω ^ 6 - (6 * (x : ℝ)) * X ω ^ 5) +
            ((15 * (x : ℝ) ^ 2) * X ω ^ 4 - (20 * (x : ℝ) ^ 3) * X ω ^ 3)) μ := by
    exact hA.add hB
  have hCD :
      Integrable
        (fun ω ↦
          ((15 * (x : ℝ) ^ 4) * X ω ^ 2 - (6 * (x : ℝ) ^ 5) * X ω) + (x : ℝ) ^ 6) μ := by
    exact hC.add (integrable_const _)
  rw [integral_add hAB hCD]
  rw [integral_add hA hB]
  rw [integral_add hC (integrable_const _)]
  rw [integral_sub hX6 (hX5.const_mul _)]
  rw [integral_sub (hX4.const_mul _) (hX3.const_mul _)]
  rw [integral_sub (hX2.const_mul _) (hX.const_mul _)]
  simp_rw [integral_const_mul]
  rw [integral_const]
  rw [hInt6, hInt5, hInt4, hInt3, hInt2, hmean]
  simp [μ]
  ring

/-- The fourth moment of the time-`t` kernel row about its starting state `y` is
`24 * y * t ^ 3 + 12 * y ^ 2 * t ^ 2` for a realized Feller branching diffusion. -/
private lemma branchingDiffusionKernelRow_fourthCenteredMoment
    (hY : IsMarkovProcessRealization κ P Y) (hκ : HasFellerBranchingLaplaceRows κ)
    (t y : NNReal) :
    ∫ z, (((z : ℝ) - (y : ℝ)) ^ 4) ∂κ t y =
      24 * (y : ℝ) * (t : ℝ) ^ 3 + 12 * (y : ℝ) ^ 2 * (t : ℝ) ^ 2 := by
  have hcentral :
      centralMoment (fun ω ↦ (Y t ω : ℝ)) 4 (P y : Measure Ω) =
        24 * (y : ℝ) * (t : ℝ) ^ 3 + 12 * (y : ℝ) ^ 2 * (t : ℝ) ^ 2 :=
    branchingDiffusion_fourth_centralMoment hY hκ (x := y) (t := t)
  have hmean :
      (P y : Measure Ω)[fun ω ↦ (Y t ω : ℝ)] = (y : ℝ) :=
    by simpa [moment_one] using branchingDiffusion_first_moment hY hκ (x := y) (t := t)
  have hrealization :
      ∫ ω, (((Y t ω : ℝ) - (y : ℝ)) ^ 4) ∂(P y : Measure Ω) =
        24 * (y : ℝ) * (t : ℝ) ^ 3 + 12 * (y : ℝ) ^ 2 * (t : ℝ) ^ 2 := by
    -- The first moment is the starting state.
    simpa [ProbabilityTheory.centralMoment, hmean] using hcentral
  -- Proof comment: push the fourth-power observable through the time-`t` marginal identity to
  -- replace the realized process by the kernel row itself.
  calc
    ∫ z, (((z : ℝ) - (y : ℝ)) ^ 4) ∂κ t y =
        ∫ z, (((z : ℝ) - (y : ℝ)) ^ 4) ∂((P y : Measure Ω).map (Y t)) := by
          rw [hY.transition_eq y t]
    _ = ∫ ω, (((Y t ω : ℝ) - (y : ℝ)) ^ 4) ∂(P y : Measure Ω) := by
          symm
          rw [MeasureTheory.integral_map (hY.measurable_process t).aemeasurable]
          · fun_prop
    _ = 24 * (y : ℝ) * (t : ℝ) ^ 3 + 12 * (y : ℝ) ^ 2 * (t : ℝ) ^ 2 := hrealization

/-- The fourth power of the increment of a realized Feller branching diffusion from
time `s` to `s + t` is integrable under each starting law `P x`. -/
theorem branchingDiffusion_integrable_increment_pow_four
    (hY : IsMarkovProcessRealization κ P Y) (hκ : HasFellerBranchingLaplaceRows κ)
    (x s t : NNReal) :
    Integrable (fun ω ↦ (((Y (s + t) ω : ℝ) - Y s ω) ^ 4)) (P x : Measure Ω) := by
  let μ : Measure Ω := (P x : Measure Ω)
  have hpow4_now : Integrable (fun ω ↦ ((Y (s + t) ω : ℝ) ^ 4)) μ :=
    branchingDiffusion_integrable_pow hY hκ x (s + t) 4
  have hpow4_prev : Integrable (fun ω ↦ ((Y s ω : ℝ) ^ 4)) μ :=
    branchingDiffusion_integrable_pow hY hκ x s 4
  have habs4_now : Integrable (fun ω ↦ |(Y (s + t) ω : ℝ)| ^ 4) μ := by
    refine hpow4_now.congr ?_
    filter_upwards with ω
    simp
  have habs4_prev : Integrable (fun ω ↦ |(Y s ω : ℝ)| ^ 4) μ := by
    refine hpow4_prev.congr ?_
    filter_upwards with ω
    simp
  have hdom :
      Integrable (fun ω ↦ 8 * (|(Y (s + t) ω : ℝ)| ^ 4 + |(Y s ω : ℝ)| ^ 4)) μ :=
    (habs4_now.add habs4_prev).const_mul 8
  have hmeas :
      AEStronglyMeasurable (fun ω ↦ (((Y (s + t) ω : ℝ) - Y s ω) ^ 4)) μ := by
    exact
      ((((continuous_subtype_val : Continuous fun y : NNReal ↦ (y : ℝ)).measurable.comp
        (hY.measurable_process (s + t))).aemeasurable.aestronglyMeasurable).sub
        (((continuous_subtype_val : Continuous fun y : NNReal ↦ (y : ℝ)).measurable.comp
          (hY.measurable_process s)).aemeasurable.aestronglyMeasurable)).pow 4
  refine Integrable.mono' hdom hmeas ?_
  filter_upwards with ω
  have habs :
      |((Y (s + t) ω : NNReal) : ℝ) - Y s ω| ≤
        |(Y (s + t) ω : ℝ)| + |(Y s ω : ℝ)| := by
    simpa using (_root_.abs_sub_le ((Y (s + t) ω : ℝ)) 0 (Y s ω : ℝ))
  have hpow :
      |((Y (s + t) ω : NNReal) : ℝ) - Y s ω| ^ 4 ≤
        (|(Y (s + t) ω : ℝ)| + |(Y s ω : ℝ)|) ^ 4 := by
    gcongr
  have hsum :
      (|(Y (s + t) ω : ℝ)| + |(Y s ω : ℝ)|) ^ 4 ≤
        8 * (|(Y (s + t) ω : ℝ)| ^ 4 + |(Y s ω : ℝ)| ^ 4) := by
    have hnonneg :
        0 ≤
          8 * (|(Y (s + t) ω : ℝ)| ^ 4 + |(Y s ω : ℝ)| ^ 4) -
            (|(Y (s + t) ω : ℝ)| + |(Y s ω : ℝ)|) ^ 4 := by
      have hfac :
          8 * (|(Y (s + t) ω : ℝ)| ^ 4 + |(Y s ω : ℝ)| ^ 4) -
              (|(Y (s + t) ω : ℝ)| + |(Y s ω : ℝ)|) ^ 4 =
            (|(Y (s + t) ω : ℝ)| - |(Y s ω : ℝ)|) ^ 2 *
              (7 * |(Y (s + t) ω : ℝ)| ^ 2 +
                10 * |(Y (s + t) ω : ℝ)| * |(Y s ω : ℝ)| +
                7 * |(Y s ω : ℝ)| ^ 2) := by
        ring
      rw [hfac]
      positivity
    linarith
  have hineq :
      |((Y (s + t) ω : NNReal) : ℝ) - Y s ω| ^ 4 ≤
        8 * (|(Y (s + t) ω : ℝ)| ^ 4 + |(Y s ω : ℝ)| ^ 4) := hpow.trans hsum
  simpa [Real.norm_eq_abs, abs_pow] using hineq

/-- For a realized Feller branching diffusion started at `x`, the fourth moment of
the increment from `s` to `s + t` is `24 * x * t ^ 3 + 12 * (2 * s * x + x ^ 2) * t ^ 2`. -/
theorem branchingDiffusion_increment_fourth_moment
    (hY : IsMarkovProcessRealization κ P Y) (hκ : HasFellerBranchingLaplaceRows κ)
    (x s t : NNReal) :
    ∫ ω, (((Y (s + t) ω : ℝ) - Y s ω) ^ 4) ∂(P x : Measure Ω) =
      24 * (x : ℝ) * (t : ℝ) ^ 3 +
        12 * (2 * (s : ℝ) * (x : ℝ) + (x : ℝ) ^ 2) * (t : ℝ) ^ 2 := by
  let μ : Measure Ω := (P x : Measure Ω)
  let pairMap : Ω → NNReal × NNReal := fun ω ↦ (Y s ω, Y (s + t) ω)
  let F : NNReal × NNReal → ℝ := fun p ↦ (((p.2 : ℝ) - (p.1 : ℝ)) ^ 4)
  have hpair_meas : Measurable pairMap := by
    -- Proof comment: the present/future pair map is measurable coordinatewise.
    simpa [pairMap] using (hY.measurable_process s).prodMk (hY.measurable_process (s + t))
  have hF_meas : Measurable F := by
    -- Proof comment: the quartic observable on the state pair is continuous.
    fun_prop
  have hinc_int :
      Integrable (fun ω ↦ (((Y (s + t) ω : ℝ) - Y s ω) ^ 4)) μ :=
    branchingDiffusion_integrable_increment_pow_four hY hκ x s t
  have hjoint_int : Integrable F (μ.map pairMap) := by
    -- Proof comment: push the already-integrable quartic increment through the pair map.
    refine
      (MeasureTheory.integrable_map_measure (μ := μ) (f := pairMap) (g := F)
        hF_meas.aestronglyMeasurable hpair_meas.aemeasurable).2 ?_
    exact hinc_int
  have hcomp_int : Integrable F (((μ.map (Y s)) ⊗ₘ κ t)) := by
    -- Proof comment: the present/future pair law agrees with the composition product.
    rw [hY.toKernelTransitions.map_pair_eq_compProd x s t] at hjoint_int
    simpa using hjoint_int
  have hmap1_int : Integrable (fun y : NNReal ↦ (y : ℝ)) (μ.map (Y s)) := by
    refine
      (MeasureTheory.integrable_map_measure (μ := μ) (f := Y s)
        (g := fun y : NNReal ↦ (y : ℝ))
        (continuous_subtype_val : Continuous fun y : NNReal ↦ (y : ℝ)).aestronglyMeasurable
        (hY.measurable_process s).aemeasurable).2 ?_
    exact branchingDiffusion_integrable hY hκ x s
  have hmap2_int : Integrable (fun y : NNReal ↦ (y : ℝ) ^ 2) (μ.map (Y s)) := by
    refine
      (MeasureTheory.integrable_map_measure (μ := μ) (f := Y s)
        (g := fun y : NNReal ↦ (y : ℝ) ^ 2)
        (by fun_prop) (hY.measurable_process s).aemeasurable).2 ?_
    exact branchingDiffusion_integrable_pow hY hκ x s 2
  have hmap1 :
      ∫ y, (y : ℝ) ∂(μ.map (Y s)) = (x : ℝ) := by
    -- Proof comment: the present-state mean is the first moment at time `s`.
    rw [MeasureTheory.integral_map (hY.measurable_process s).aemeasurable]
    · simpa [μ, moment_one] using branchingDiffusion_first_moment hY hκ (x := x) (t := s)
    · exact (continuous_subtype_val : Continuous fun y : NNReal ↦ (y : ℝ)).aestronglyMeasurable
  have hmap2 :
      ∫ y, (y : ℝ) ^ 2 ∂(μ.map (Y s)) =
        2 * (x : ℝ) * (s : ℝ) + (x : ℝ) ^ 2 := by
    -- Proof comment: the present-state quadratic moment is the second moment at time `s`.
    rw [MeasureTheory.integral_map (hY.measurable_process s).aemeasurable]
    · simpa [μ, moment_def] using branchingDiffusion_second_moment hY hκ (x := x) (t := s)
    · fun_prop
  have hpoly :
      ∫ y, (24 * (y : ℝ) * (t : ℝ) ^ 3 + 12 * (y : ℝ) ^ 2 * (t : ℝ) ^ 2) ∂(μ.map (Y s)) =
        24 * (x : ℝ) * (t : ℝ) ^ 3 +
          12 * (2 * (s : ℝ) * (x : ℝ) + (x : ℝ) ^ 2) * (t : ℝ) ^ 2 := by
    have hpoly_fun :
        (fun y : NNReal ↦ 24 * (y : ℝ) * (t : ℝ) ^ 3 + 12 * (y : ℝ) ^ 2 * (t : ℝ) ^ 2) =
          (fun y : NNReal ↦
            (24 * (t : ℝ) ^ 3) * (y : ℝ) + (12 * (t : ℝ) ^ 2) * ((y : ℝ) ^ 2)) := by
      funext y
      ring
    rw [hpoly_fun, integral_add (hmap1_int.const_mul _) (hmap2_int.const_mul _)]
    simp_rw [integral_const_mul]
    rw [hmap1, hmap2]
    ring
  -- Proof comment: factor the pair law, evaluate the inner kernel-row fourth moment, and then
  -- substitute the present-state first and second moments.
  calc
    ∫ ω, (((Y (s + t) ω : ℝ) - Y s ω) ^ 4) ∂μ =
        ∫ p, F p ∂(μ.map pairMap) := by
          symm
          rw [MeasureTheory.integral_map hpair_meas.aemeasurable hF_meas.aestronglyMeasurable]
    _ = ∫ p, F p ∂(((μ.map (Y s)) ⊗ₘ κ t)) := by
          rw [hY.toKernelTransitions.map_pair_eq_compProd x s t]
    _ = ∫ y, ∫ z, (((z : ℝ) - (y : ℝ)) ^ 4) ∂κ t y ∂(μ.map (Y s)) := by
          -- Local instance justification (proof-local temporary data): the composition-product integral requires the S-finite instance for the lag kernel derived from the realization.
          letI : IsMarkovKernel (κ t) := hY.toKernelTransitions.isMarkovKernel t
          simpa [F] using
            (MeasureTheory.Measure.integral_compProd (μ := μ.map (Y s)) (κ := κ t) hcomp_int)
    _ = ∫ y, (24 * (y : ℝ) * (t : ℝ) ^ 3 + 12 * (y : ℝ) ^ 2 * (t : ℝ) ^ 2)
          ∂(μ.map (Y s)) := by
          refine integral_congr_ae <| Filter.Eventually.of_forall fun y ↦ ?_
          simpa using branchingDiffusionKernelRow_fourthCenteredMoment hY hκ t y
    _ =
        24 * (x : ℝ) * (t : ℝ) ^ 3 +
          12 * (2 * (s : ℝ) * (x : ℝ) + (x : ℝ) ^ 2) * (t : ℝ) ^ 2 := hpoly

end ProbabilityTheory
