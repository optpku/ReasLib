/-
Source: https://github.com/YuanheZ/lean-stat-learning-theory
-/

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Copyright (c) 2026 Yuanhe Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren, ReasLib, lean-stat-learning-theory, Yuanhe Zhang, Jason D. Lee, Fanghui Liu
-/

module

public import Mathlib.Data.EReal.Basic
public import Mathlib.Probability.Moments.MGFAnalytic

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Integral
import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cumulant-generating functions

For a finite measure the parameters of exponential integrability form a
nonempty interval. The cumulant-generating function is smooth in the interior
of its domain, and its extended-real version takes the value `⊤` outside
the domain. For a random variable that is not almost surely constant, the function is strictly
convex on a symmetric open interval of exponential integrability. With positive
mean, any nonzero root in that interval is negative.

For a probability measure, exponential Jensen bounds the mean by the
cumulant-generating function divided by a positive tilt.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapters 6, 10, and 23.
-/

public section

open MeasureTheory Set
open scoped BigOperators ProbabilityTheory Topology

namespace ProbabilityTheory

universe u

variable {Ω : Type u} [MeasurableSpace Ω]

/-- For a finite measure `P`, the set of real parameters `t` for which
`ω ↦ exp (t * X ω)` is integrable with respect to `P` is a nonempty interval. -/
theorem nonempty_ordConnected_integrableExpSet (P : Measure Ω) [IsFiniteMeasure P]
    (X : Ω → ℝ) :
    (integrableExpSet X P).Nonempty ∧ OrdConnected (integrableExpSet X P) := by
  refine ⟨⟨0, ?_⟩, convex_integrableExpSet.ordConnected⟩
  change Integrable (fun ω ↦ Real.exp (0 * X ω)) P
  simpa only [zero_mul, Real.exp_zero] using (integrable_const (μ := P) (1 : ℝ))

/-- For an arbitrary measure `P`, the cumulant-generating function `cgf X P`, the logarithm of
the exponential integral, is infinitely differentiable on the interior of the set of parameters
`t` for which `ω ↦ exp (t * X ω)` is integrable with respect to `P`. -/
theorem contDiffOn_cgf (P : Measure Ω) (X : Ω → ℝ) :
    ContDiffOn ℝ ⊤ (cgf X P) (interior (integrableExpSet X P)) :=
  analyticOn_cgf.contDiffOn_of_completeSpace

open Classical in
/-- The extended logarithmic moment-generating function `Λ(X; P)`, equal to `cgf X P` on the
exponential-integrability domain and `⊤` outside it. -/
@[expose] noncomputable def extendedLogMomentGeneratingFunction
    (X : Ω → ℝ) (P : Measure Ω) (t : ℝ) : EReal :=
  if t ∈ integrableExpSet X P then
    (cgf X P t : EReal)
  else
    ⊤

scoped[ProbabilityTheory] notation "Λ(" X "; " P ")" => extendedLogMomentGeneratingFunction X P

/-- On the effective domain, `Λ(X; P)` agrees with the ordinary cumulant-generating function. -/
theorem extendedLogMomentGeneratingFunction_eq_cgf_of_mem_integrableExpSet
    (X : Ω → ℝ) (P : Measure Ω) {t : ℝ} (ht : t ∈ integrableExpSet X P) :
    Λ(X; P) t = (cgf X P t : EReal) := by
  -- Unfold the definition and simplify the `if` with the domain membership.
  simp [extendedLogMomentGeneratingFunction, ht]

/-- Outside the effective domain, `Λ(X; P)` takes the value `⊤`. -/
theorem extendedLogMomentGeneratingFunction_eq_top_of_not_mem_integrableExpSet
    (X : Ω → ℝ) (P : Measure Ω) {t : ℝ} (ht : t ∉ integrableExpSet X P) :
    Λ(X; P) t = ⊤ := by
  -- Unfold the definition and simplify the `if` with the excluded parameter.
  simp [extendedLogMomentGeneratingFunction, ht]

/-- Almost-everywhere equal random variables have the same cumulant-generating function. -/
theorem cgf_congr {μ : Measure Ω} {X X' : Ω → ℝ} (h : X =ᵐ[μ] X') (θ : ℝ) :
    cgf X μ θ = cgf X' μ θ := by
  rw [cgf, cgf, mgf_congr h]

section

variable {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ} {δ : ℝ}

/-- The cumulant-generating function of an almost surely nonconstant random variable is
strictly convex on an open interval of finite exponential moments. -/
theorem cgf_strictConvexOn_Ioo
    (hX_not_ae_const : ¬ ∃ c : ℝ, X =ᵐ[μ] fun _ ↦ c)
    (hX_exp_int : ∀ θ ∈ Set.Ioo (-δ) δ, Integrable (fun ω ↦ Real.exp (θ * X ω)) μ) :
    StrictConvexOn ℝ (Set.Ioo (-δ) δ) (cgf X μ) := by
  have hInterior : Set.Ioo (-δ) δ ⊆ interior (integrableExpSet X μ) :=
    isOpen_Ioo.subset_interior_iff.mpr hX_exp_int
  have hcont : ContinuousOn (cgf X μ) (Set.Ioo (-δ) δ) := by
    refine (ProbabilityTheory.analyticOn_cgf (X := X) (μ := μ)).continuousOn.mono ?_
    intro x hx
    exact hInterior hx
  have hderiv2_pos : ∀ x ∈ Set.Ioo (-δ) δ, 0 < (deriv^[2] (cgf X μ)) x := by
    intro x hx
    have hx_int :
        x ∈ interior (integrableExpSet X μ) :=
      hInterior hx
    have hmgf_pos : 0 < mgf X μ x := ProbabilityTheory.mgf_pos (hX_exp_int x hx)
    have hnonneg :
        0 ≤ᵐ[μ] fun ω ↦
          (X ω - deriv (cgf X μ) x) ^ 2 * Real.exp (x * X ω) := by
      filter_upwards with ω
      positivity
    have hint1 :
        Integrable (fun ω ↦ X ω * Real.exp (x * X ω)) μ := by
      convert ProbabilityTheory.integrable_pow_mul_exp_of_mem_interior_integrableExpSet
        (X := X) (μ := μ) hx_int 1 using 1
      simp
    have hint2 :
        Integrable (fun ω ↦ (X ω) ^ 2 * Real.exp (x * X ω)) μ := by
      simpa using ProbabilityTheory.integrable_pow_mul_exp_of_mem_interior_integrableExpSet
        (X := X) (μ := μ) hx_int 2
    have hint0 :
        Integrable (fun ω ↦ Real.exp (x * X ω)) μ := by
      exact interior_subset (s := integrableExpSet X μ) hx_int
    have hint :
        Integrable (fun ω ↦
          (X ω - deriv (cgf X μ) x) ^ 2 * Real.exp (x * X ω)) μ := by
      -- Expand the square and use the standard exponential-moment integrability lemmas.
      have hterm :
          Integrable (fun ω ↦
            (X ω) ^ 2 * Real.exp (x * X ω) -
              (2 * deriv (cgf X μ) x) * (X ω * Real.exp (x * X ω)) +
              deriv (cgf X μ) x ^ 2 * Real.exp (x * X ω)) μ :=
        (hint2.sub ((hint1.const_mul (2 * deriv (cgf X μ) x)))).add
          (hint0.const_mul (deriv (cgf X μ) x ^ 2))
      have hexpand :
          (fun ω ↦
            (X ω - deriv (cgf X μ) x) ^ 2 * Real.exp (x * X ω)) =
          (fun ω ↦
            (X ω) ^ 2 * Real.exp (x * X ω) -
              (2 * deriv (cgf X μ) x) * (X ω * Real.exp (x * X ω)) +
              deriv (cgf X μ) x ^ 2 * Real.exp (x * X ω)) := by
        funext ω
        ring
      simpa [hexpand] using hterm
    have hneq :
        ∫ ω, (X ω - deriv (cgf X μ) x) ^ 2 * Real.exp (x * X ω) ∂μ ≠ 0 := by
      intro hzero
      have hae_zero :
          (fun ω ↦
            (X ω - deriv (cgf X μ) x) ^ 2 * Real.exp (x * X ω)) =ᵐ[μ] 0 :=
        (integral_eq_zero_iff_of_nonneg_ae hnonneg hint).mp hzero
      have hconst :
          X =ᵐ[μ] fun _ ↦ deriv (cgf X μ) x := by
        filter_upwards [hae_zero] with ω hω
        have hsquare :
            (X ω - deriv (cgf X μ) x) ^ 2 = 0 := by
          exact (mul_eq_zero.mp hω).resolve_right (by positivity)
        exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero hsquare)
      exact hX_not_ae_const ⟨deriv (cgf X μ) x, hconst⟩
    have hderiv2 :
        iteratedDeriv 2 (cgf X μ) x =
          μ[fun ω ↦
            (X ω - deriv (cgf X μ) x) ^ 2 * Real.exp (x * X ω)] / mgf X μ x := by
      exact ProbabilityTheory.iteratedDeriv_two_cgf_eq_integral (X := X) (μ := μ) hx_int
    rw [← iteratedDeriv_eq_iterate, hderiv2]
    exact div_pos (lt_of_le_of_ne (integral_nonneg_of_ae hnonneg) (Ne.symm hneq)) hmgf_pos
  exact strictConvexOn_of_deriv2_pos' (convex_Ioo (-δ) δ) hcont hderiv2_pos

/-- For a random variable of positive mean, every nonzero root of its cumulant-generating
function in the open interval of exponential integrability is negative. -/
theorem cgf_root_neg_of_mean_pos {θStar : ℝ}
    (hX_exp_int : ∀ θ ∈ Set.Ioo (-δ) δ, Integrable (fun ω ↦ Real.exp (θ * X ω)) μ)
    (hX_mean_pos : 0 < μ[X]) (hθStar : θStar ∈ Set.Ioo (-δ) δ)
    (hroot : cgf X μ θStar = 0) (hθStar_ne : θStar ≠ 0) :
    θStar < 0 := by
  have hInterior : Set.Ioo (-δ) δ ⊆ interior (integrableExpSet X μ) :=
    isOpen_Ioo.subset_interior_iff.mpr hX_exp_int
  have hX_not_ae_const : ¬ ∃ c : ℝ, X =ᵐ[μ] fun _ ↦ c := by
    intro hconst
    rcases hconst with ⟨c, hc⟩
    have hcgf_const : cgf X μ θStar = θStar * c :=
      (cgf_congr hc θStar).trans (cgf_const c)
    have hc_zero : c = 0 := by
      have hmul_zero : θStar * c = 0 := by
        linarith [hroot, hcgf_const]
      exact (mul_eq_zero.mp hmul_zero).resolve_left hθStar_ne
    have hmean_eq : μ[X] = c := by
      simpa using integral_congr_ae hc
    linarith
  have hzero_mem : (0 : ℝ) ∈ Set.Ioo (-δ) δ := by
    constructor <;> linarith [hθStar.1, hθStar.2]
  have hzero_int :
      (0 : ℝ) ∈ interior (integrableExpSet X μ) :=
    hInterior hzero_mem
  have hdiff : DifferentiableAt ℝ (cgf X μ) 0 := by
    exact (ProbabilityTheory.analyticAt_cgf (X := X) (μ := μ) hzero_int).differentiableAt
  have hderiv : deriv (cgf X μ) 0 = μ[X] := by
    simpa using ProbabilityTheory.deriv_cgf_zero (X := X) (μ := μ) hzero_int
  have hsc := cgf_strictConvexOn_Ioo (X := X) (μ := μ) (δ := δ)
    hX_not_ae_const hX_exp_int
  have hzero : cgf X μ 0 = 0 := by
    simp
  by_contra hneg
  have hnonneg : 0 ≤ θStar := by
    linarith
  have hpos : 0 < θStar := lt_of_le_of_ne hnonneg (Ne.symm hθStar_ne)
  have hslope_lt :
      deriv (cgf X μ) 0 < slope (cgf X μ) 0 θStar :=
    StrictConvexOn.deriv_lt_slope hsc hzero_mem hθStar hpos hdiff
  have hslope_zero : slope (cgf X μ) 0 θStar = 0 := by
    simp [slope_def_field, hzero, hroot]
  linarith [hX_mean_pos, hderiv, hslope_lt, hslope_zero]

end

open Real

/-- Under a probability measure, the exponential of the mean is at most the mean
of the exponential when both the variable and its exponential are integrable. -/
private theorem jensen_exp {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → ℝ} (hX_int : Integrable X μ) (hexpX_int : Integrable (fun ω => exp (X ω)) μ) :
    exp (∫ ω, X ω ∂μ) ≤ ∫ ω, exp (X ω) ∂μ := by
  have hconv : ConvexOn ℝ Set.univ exp := convexOn_exp
  have hcont : ContinuousOn exp Set.univ := continuous_exp.continuousOn
  have hclosed : IsClosed (Set.univ : Set ℝ) := isClosed_univ
  exact hconv.map_integral_le hcont hclosed (by simp) hX_int hexpX_int

/-- For a positive tilt `t`, the mean of an integrable random variable is at most
`(1/t) · log E[exp(tX)]` when the tilted exponential is integrable. This follows
from exponential Jensen under the probability measure. -/
theorem mean_le_log_mgf {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → ℝ} (hX_int : Integrable X μ)
    {t : ℝ} (ht : 0 < t) (hexpX_int : Integrable (fun ω => exp (t * X ω)) μ) :
    ∫ ω, X ω ∂μ ≤ (1/t) * log (∫ ω, exp (t * X ω) ∂μ) := by
  have htX_int : Integrable (fun ω => t * X ω) μ := hX_int.const_mul t
  have h := jensen_exp htX_int hexpX_int
  have h1 : ∫ ω, t * X ω ∂μ = t * ∫ ω, X ω ∂μ := integral_const_mul t X
  -- h : exp (∫ x, t * X x ∂μ) ≤ ∫ x, exp (t * X x) ∂μ
  have h2 : t * ∫ ω, X ω ∂μ ≤ log (∫ ω, exp (t * X ω) ∂μ) := by
    have hexp_bound : exp (t * ∫ ω, X ω ∂μ) ≤ ∫ ω, exp (t * X ω) ∂μ := h1 ▸ h
    calc t * ∫ ω, X ω ∂μ = log (exp (t * ∫ ω, X ω ∂μ)) := (log_exp _).symm
      _ ≤ log (∫ ω, exp (t * X ω) ∂μ) := log_le_log (exp_pos _) hexp_bound
  have h3 : ∫ ω, X ω ∂μ ≤ (1/t) * log (∫ ω, exp (t * X ω) ∂μ) := by
    have h2' : (∫ ω, X ω ∂μ) * t ≤ log (∫ ω, exp (t * X ω) ∂μ) := by linarith
    calc ∫ ω, X ω ∂μ = (∫ ω, X ω ∂μ) * t / t := by field_simp
      _ ≤ log (∫ ω, exp (t * X ω) ∂μ) / t := by apply div_le_div_of_nonneg_right h2' (le_of_lt ht)
      _ = (1/t) * log (∫ ω, exp (t * X ω) ∂μ) := by ring
  exact h3

/-- Multiplying a real random variable by `a` multiplies the argument of its CGF by `a`. -/
lemma cgf_const_mul {μ : Measure Ω} {Y : Ω → ℝ} (a θ : ℝ) :
    cgf (fun ω => a * Y ω) μ θ = cgf Y μ (a * θ) := by
  rw [cgf, cgf, mgf_const_mul]

/-- A finite sum of independent, almost-everywhere measurable real variables has an
integrable exponential tilt whenever each summand has an integrable tilt at the same parameter. -/
lemma iIndepFun.integrable_exp_mul_sum₀ {ι : Type*} {μ : Measure Ω} [IsFiniteMeasure μ]
    {X : ι → Ω → ℝ}
    (h_indep : iIndepFun X μ) (h_meas : ∀ i, AEMeasurable (X i) μ)
    {s : Finset ι} {t : ℝ}
    (h_int : ∀ i ∈ s, Integrable (fun ω => exp (t * X i ω)) μ) :
    Integrable (fun ω => exp (t * (∑ i ∈ s, X i) ω)) μ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp
  | insert i s hi_notin_s h_rec =>
      have h_int_s : ∀ j ∈ s, Integrable (fun ω : Ω => exp (t * X j ω)) μ :=
        fun j hj => h_int j (Finset.mem_insert_of_mem hj)
      specialize h_rec h_int_s
      rw [Finset.sum_insert hi_notin_s]
      refine IndepFun.integrable_exp_mul_add ?_ (h_int i (Finset.mem_insert_self _ _)) h_rec
      exact (h_indep.indepFun_finsetSum_of_notMem₀ h_meas hi_notin_s).symm

end ProbabilityTheory

open ProbabilityTheory Real in
/-- If `exp(l * Y)` is integrable for all `l : ℝ`, then `Y` is integrable.

This follows from the fact that when `integrableExpSet Y μ = univ`, we have
`0 ∈ interior(integrableExpSet Y μ)`, and Mathlib provides that `Y^p` is
integrable for any `p ≥ 0` in this case. -/
lemma integrable_of_integrable_exp_all {Ω : Type*} [MeasurableSpace Ω]
    {Y : Ω → ℝ} {μ : Measure Ω}
    (h : ∀ l : ℝ, Integrable (fun ω => exp (l * Y ω)) μ) :
    Integrable Y μ := by
  have h_set_eq : integrableExpSet Y μ = Set.univ := by
    ext t
    simp only [integrableExpSet, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact h t
  have h_interior : (0 : ℝ) ∈ interior (integrableExpSet Y μ) := by
    rw [h_set_eq, interior_univ]
    exact Set.mem_univ _
  exact integrable_of_mem_interior_integrableExpSet h_interior
