/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Probability.Moments.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Growth of absolute moments

This module formulates convergence and boundedness conditions for the
normalized roots `E[|X|^n]^(1/n) / n` of finite absolute moments. On a
probability space these conditions yield integrability of `exp (t * |X|)`
for some positive `t`. The estimates compare the factorial-scaled moments
with a geometric series.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 15, for
  the moment determinacy and independence results using the growth conditions.
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology ProbabilityTheory

noncomputable section

namespace MeasureTheory.Measure

/-- A law on `ℝ` has the finite absolute-moment root-growth limit property if all of its
absolute moments are finite and the normalized nth roots of those absolute moments converge to a
finite real limit. -/
@[expose] def HasFiniteAbsoluteMomentRootLimit (μ : Measure ℝ) : Prop :=
  (∀ n : ℕ, Integrable (fun x : ℝ ↦ |x| ^ n) μ) ∧
    ∃ α : ℝ,
      Tendsto
        (fun n : ℕ ↦ ((n : ℝ)⁻¹) * Real.rpow (moment (fun x : ℝ ↦ |x|) n μ) (1 / (n : ℝ)))
        atTop (𝓝 α)

/-- Finite absolute-moment root-growth limit is exactly finiteness of all absolute moments together
with convergence of the normalized absolute-moment roots. -/
@[simp]
theorem hasFiniteAbsoluteMomentRootLimit_iff (μ : Measure ℝ) :
    Measure.HasFiniteAbsoluteMomentRootLimit μ ↔
      (∀ n : ℕ, Integrable (fun x : ℝ ↦ |x| ^ n) μ) ∧
        ∃ α : ℝ,
          Tendsto
            (fun n : ℕ ↦
              ((n : ℝ)⁻¹) * Real.rpow (moment (fun x : ℝ ↦ |x|) n μ) (1 / (n : ℝ)))
            atTop (𝓝 α) := by
  rfl

end MeasureTheory.Measure

namespace ProbabilityTheory

universe u

variable {Ω : Type u} [MeasurableSpace Ω]

/-- A real random variable has the finite absolute-moment root-growth limit property if
it is measurable and its law has the corresponding property. -/
@[expose] def HasFiniteAbsoluteMomentRootLimit (P : Measure Ω) (X : Ω → ℝ) : Prop :=
  Measurable X ∧ Measure.HasFiniteAbsoluteMomentRootLimit (P.map X)

/-- The finite absolute-moment root-growth property is exactly measurability together
with the corresponding property of the pushforward law. -/
@[simp]
theorem hasFiniteAbsoluteMomentRootLimit_iff (P : Measure Ω) (X : Ω → ℝ) :
    HasFiniteAbsoluteMomentRootLimit P X ↔
      Measurable X ∧ Measure.HasFiniteAbsoluteMomentRootLimit (P.map X) := by
  rfl

/-- A real random variable satisfies the finite absolute-moment root-growth limsup
hypothesis if it is measurable, all of its absolute moments are finite, and the normalized nth
roots of those absolute moments are bounded above along `atTop`. -/
@[expose] def HasFiniteAbsoluteMomentRootLimsup (P : Measure Ω) [IsFiniteMeasure P] (X : Ω → ℝ) : Prop :=
  Measurable X ∧
    (∀ n : ℕ, Integrable (fun ω ↦ |X ω| ^ n) P) ∧
      Filter.IsBoundedUnder (· ≤ ·) Filter.atTop
        (fun n : ℕ ↦ ((n : ℝ)⁻¹) * Real.rpow (moment (fun ω ↦ |X ω|) n P) (1 / (n : ℝ)))

/-- Finite absolute-moment root-growth limsup is exactly measurability, finiteness of all absolute
moments, and boundedness of the normalized absolute-moment roots. -/
@[simp] theorem hasFiniteAbsoluteMomentRootLimsup_iff (P : Measure Ω) [IsFiniteMeasure P]
    (X : Ω → ℝ) :
    HasFiniteAbsoluteMomentRootLimsup P X ↔
      Measurable X ∧
        (∀ n : ℕ, Integrable (fun ω ↦ |X ω| ^ n) P) ∧
          Filter.IsBoundedUnder (· ≤ ·) Filter.atTop
            (fun n : ℕ ↦ ((n : ℝ)⁻¹) * Real.rpow (moment (fun ω ↦ |X ω|) n P) (1 / (n : ℝ))) := by
  rfl

/-- Integrating a scaled absolute power rewrites directly to the
corresponding scaled absolute moment. -/
private theorem integral_scaled_abs_pow_eq_scaled_moment_fun
    (P : Measure Ω) {X : Ω → ℝ} (t : ℝ) (n : ℕ) :
    ∫ ω, (t ^ n / n.factorial) * |X ω| ^ n ∂P =
      t ^ n * moment (fun ω ↦ |X ω|) n P / n.factorial := by
  -- Proof comment: pull the scalar coefficient out of the integral, then unfold `moment`.
  rw [integral_const_mul, moment]
  simp [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm]

/-- The integral of the factorial-scaled absolute power is the correspondingly scaled
absolute moment. -/
theorem integral_scaled_abs_pow_eq_scaled_moment
    (η : Measure ℝ) (t : ℝ) (n : ℕ) :
    ∫ x, (t ^ n / n.factorial) * |x| ^ n ∂η =
      t ^ n * moment (fun x : ℝ ↦ |x|) n η / n.factorial :=
  integral_scaled_abs_pow_eq_scaled_moment_fun (X := id) η t n

/-- Absolute moments are nonnegative because the integrand `|X|^n`
is pointwise nonnegative. -/
private theorem moment_abs_nonneg (P : Measure Ω) {X : Ω → ℝ} (n : ℕ) :
    0 ≤ moment (fun ω ↦ |X ω|) n P := by
  -- Proof comment: `moment` is an integral of the nonnegative function `ω ↦ |X ω|^n`.
  rw [moment]
  exact integral_nonneg_of_ae (ae_of_all _ fun ω ↦ pow_nonneg (abs_nonneg (X ω)) n)

/-- The convergent normalized absolute-moment roots eventually satisfy
a linear bound in `n`. -/
private theorem eventuallyMomentRootLe_mul_of_hasFiniteAbsoluteMomentRootLimit
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : Measure.HasFiniteAbsoluteMomentRootLimit μ) :
    ∃ D : ℝ,
      0 < D ∧
        ∀ᶠ n in Filter.atTop,
          1 ≤ n ∧
            Real.rpow (moment (fun x : ℝ ↦ |x|) n μ) (1 / (n : ℝ)) ≤ D * n := by
  rcases hμ.2 with ⟨α, hα⟩
  let D : ℝ := max (|α| + 1) 1
  let rootSeq : ℕ → ℝ := fun n ↦
    ((n : ℝ)⁻¹) * Real.rpow (moment (fun x : ℝ ↦ |x|) n μ) (1 / (n : ℝ))
  refine ⟨D, ?_, ?_⟩
  · -- Proof comment: the explicit choice `D = max (|α| + 1) 1` is strictly positive.
    dsimp [D]
    positivity
  · have hclose :
        ∀ᶠ n in Filter.atTop, |rootSeq n - α| < 1 := by
      simpa [rootSeq, Metric.ball, Real.dist_eq] using hα (Metric.ball_mem_nhds α zero_lt_one)
    filter_upwards [Filter.eventually_ge_atTop (1 : ℕ), hclose] with n hn hnear
    constructor
    · exact hn
    · have hnormalized :
          rootSeq n ≤ D := by
        have hα_le : α + 1 ≤ |α| + 1 := by
          nlinarith [le_abs_self α]
        have hUpper : rootSeq n ≤ α + 1 := by
          have hnear' := abs_lt.mp hnear
          nlinarith [hnear'.2]
        calc
          rootSeq n ≤ α + 1 := hUpper
          _ ≤ |α| + 1 := hα_le
          _ ≤ D := le_max_left _ _
      have hmul :=
        mul_le_mul_of_nonneg_left hnormalized (show 0 ≤ (n : ℝ) by positivity)
      have hn0 : (n : ℝ) ≠ 0 := by positivity
      simpa [rootSeq, D, hn0, mul_assoc, mul_left_comm, mul_comm] using hmul

/-- Stirling's lower bound implies
`(n : ℝ)^n / n.factorial ≤ (Real.exp 1)^n` for every `n ≥ 1`. -/
private theorem powDivFactorial_le_expNat {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) ^ n / n.factorial ≤ (Real.exp 1) ^ n := by
  have hsqrt_ge_one : 1 ≤ Real.sqrt (2 * Real.pi * n : ℝ) := by
    refine Real.one_le_sqrt.mpr ?_
    have hpi : 1 < Real.pi := by
      nlinarith [Real.pi_gt_three]
    have hn' : (1 : ℝ) ≤ n := by
      exact_mod_cast hn
    nlinarith
  have hstirling : ((n : ℝ) / Real.exp 1) ^ n ≤ (n.factorial : ℝ) := by
    calc
      ((n : ℝ) / Real.exp 1) ^ n = 1 * ((n : ℝ) / Real.exp 1) ^ n := by ring
      _ ≤ Real.sqrt (2 * Real.pi * n : ℝ) * ((n : ℝ) / Real.exp 1) ^ n := by
            gcongr
      _ ≤ (n.factorial : ℝ) := Stirling.le_factorial_stirling n
  have hdiv : ((n : ℝ) / Real.exp 1) ^ n / n.factorial ≤ 1 := by
    have hstirling' : ((n : ℝ) / Real.exp 1) ^ n ≤ 1 * (n.factorial : ℝ) := by
      simpa using hstirling
    exact (div_le_iff₀ (show 0 < (n.factorial : ℝ) by positivity)).2 hstirling'
  calc
    (n : ℝ) ^ n / n.factorial
        = (Real.exp 1) ^ n * (((n : ℝ) ^ n / (Real.exp 1) ^ n) / n.factorial) := by
            have hexpn : (Real.exp 1) ^ n ≠ 0 := by positivity
            field_simp [hexpn]
    _ = (Real.exp 1) ^ n * ((((n : ℝ) / Real.exp 1) ^ n) / n.factorial) := by
          rw [div_pow]
    _ ≤ (Real.exp 1) ^ n * 1 := by
          gcongr
    _ = (Real.exp 1) ^ n := by ring

/-- A linear bound on the absolute-moment root controls the
corresponding exponential-series coefficient. -/
private theorem expMomentCoeffLe_expRate_of_rootBound {a D t : ℝ} {n : ℕ}
    (ha : 0 ≤ a) (hD : 0 ≤ D) (ht : 0 ≤ t) (hn : 1 ≤ n)
    (hroot : Real.rpow a (1 / (n : ℝ)) ≤ D * n) :
    t ^ n * a / n.factorial ≤ (t * D * Real.exp 1) ^ n := by
  have hn0 : n ≠ 0 := by omega
  have hfac_nonneg : 0 ≤ ((n.factorial : ℕ) : ℝ) := by positivity
  have hroot_nonneg : 0 ≤ Real.rpow a (1 / (n : ℝ)) := Real.rpow_nonneg ha _
  have hpow : (Real.rpow a (1 / (n : ℝ))) ^ n = a := by
    -- Proof comment: recover the original moment from its normalized `n`th root.
    simpa [one_div] using (Real.rpow_inv_natCast_pow ha hn0)
  have htd_nonneg : 0 ≤ t * D := mul_nonneg ht hD
  calc
    t ^ n * a / n.factorial
        = t ^ n * (Real.rpow a (1 / (n : ℝ))) ^ n / n.factorial := by
            conv_lhs => rw [← hpow]
    _ = (t * Real.rpow a (1 / (n : ℝ))) ^ n / n.factorial := by
          rw [← mul_pow]
    _ ≤ (t * (D * n)) ^ n / n.factorial := by
          refine div_le_div_of_nonneg_right ?_ hfac_nonneg
          exact
            pow_le_pow_left₀ (mul_nonneg ht hroot_nonneg)
              (mul_le_mul_of_nonneg_left hroot ht) n
    _ = (t * D) ^ n * ((n : ℝ) ^ n / n.factorial) := by
          have hmul : t * (D * (n : ℝ)) = (t * D) * n := by ring
          rw [hmul, mul_pow]
          ring
    _ ≤ (t * D) ^ n * (Real.exp 1) ^ n := by
          exact mul_le_mul_of_nonneg_left (powDivFactorial_le_expNat hn) (pow_nonneg htd_nonneg _)
    _ = ((t * D) * Real.exp 1) ^ n := by rw [← mul_pow]
    _ = (t * D * Real.exp 1) ^ n := by simp [mul_assoc]

/-- The exponential series weighted by its natural-number index is summable at every real rate. -/
private theorem summable_nat_mul_pow_div_factorial (Λ : ℝ) :
    Summable (fun m : ℕ ↦ (m : ℝ) * Λ ^ m / m.factorial) := by
  -- Reindex the derivative of the exponential series to obtain the extra `m` factor.
  have hpow : Summable (fun m : ℕ ↦ Λ ^ m / m.factorial) :=
    Real.summable_pow_div_factorial Λ
  have hbase : Summable (fun m : ℕ ↦ Λ * (Λ ^ m / m.factorial)) :=
    hpow.mul_left Λ
  have hterm : ∀ m : ℕ,
      ((m + 1 : ℕ) : ℝ) * Λ ^ (m + 1) / (m + 1).factorial
        = Λ * (Λ ^ m / m.factorial) := by
    intro m
    rw [Nat.factorial_succ, pow_succ]
    have hm : (((m + 1).factorial : ℕ) : ℝ) ≠ 0 := by positivity
    have hm' : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hf : ((m.factorial : ℕ) : ℝ) ≠ 0 := by positivity
    -- Cancel the common `(m + 1)` factor after expanding `(m + 1)!`.
    field_simp [hm, hm', hf]
    norm_num [Nat.cast_add, Nat.cast_mul]
    ring
  have hshift :
      Summable
        (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ) * Λ ^ (m + 1) / (m + 1).factorial) :=
    hbase.congr (fun m ↦ (hterm m).symm)
  -- Shift the summable tail back to the original indexing.
  exact
    (summable_nat_add_iff
      (f := fun m : ℕ ↦ (m : ℝ) * Λ ^ m / m.factorial) 1).1 hshift

/-- Bounded normalized absolute-moment roots give an eventual linear bound on the roots. -/
private theorem eventually_moment_root_le_mul_of_rootLimsup
    (P : Measure Ω) [IsFiniteMeasure P] {X : Ω → ℝ}
    (hX : HasFiniteAbsoluteMomentRootLimsup P X) :
    ∃ C : ℝ,
      ∀ᶠ n in Filter.atTop,
        1 ≤ n ∧
          Real.rpow (moment (fun ω ↦ |X ω|) n P) (1 / (n : ℝ)) ≤ C * n := by
  rcases hX with ⟨-, -, hX_bdd⟩
  rcases hX_bdd with ⟨C, hC⟩
  refine ⟨C, ?_⟩
  -- Combine the eventual boundedness from the source hypothesis with the eventual positivity of `n`.
  filter_upwards [Filter.eventually_ge_atTop (1 : ℕ), hC] with n hn hCn
  constructor
  · exact hn
  · have hn0 : (n : ℝ) ≠ 0 := by positivity
    have hmul :=
      mul_le_mul_of_nonneg_left hCn (show 0 ≤ (n : ℝ) by positivity)
    simpa [mul_assoc, hn0, mul_comm, mul_left_comm] using hmul

/-- An eventual positive linear root bound yields an eventual geometric bound on the
exponential-series coefficients with ratio `1 / 2`. -/
private theorem exists_pos_eventually_scaled_moment_le_half_pow_of_root_bound
    (P : Measure Ω) {X : Ω → ℝ}
    {D : ℝ} (hD : 0 < D)
    (hroot : ∀ᶠ n in Filter.atTop, 1 ≤ n ∧
      Real.rpow (moment (fun ω ↦ |X ω|) n P) (1 / (n : ℝ)) ≤ D * n) :
    ∃ t : ℝ, 0 < t ∧
      ∀ᶠ n in Filter.atTop,
        t ^ n * moment (fun ω ↦ |X ω|) n P / n.factorial ≤ (1 / 2 : ℝ) ^ n := by
  let t : ℝ := (2 * D * Real.exp 1)⁻¹
  have ht : 0 < t := by
    dsimp [t]
    positivity
  have hRate : t * D * Real.exp 1 = (1 / 2 : ℝ) := by
    dsimp [t]
    field_simp [hD.ne', (Real.exp_pos 1).ne']
  refine ⟨t, ht, ?_⟩
  filter_upwards [hroot] with n hn
  simpa [hRate] using
    expMomentCoeffLe_expRate_of_rootBound (moment_abs_nonneg P n) hD.le ht.le hn.1 hn.2

/-- The limsup hypothesis yields an eventual geometric bound on the
exponential-series coefficients with ratio `1 / 2`. -/
private theorem exists_pos_eventually_scaled_moment_le_half_pow
    (P : Measure Ω) [IsProbabilityMeasure P] {X : Ω → ℝ}
    (hX : HasFiniteAbsoluteMomentRootLimsup P X) :
    ∃ t : ℝ, 0 < t ∧
      ∀ᶠ n in Filter.atTop,
        t ^ n * moment (fun ω ↦ |X ω|) n P / n.factorial ≤ (1 / 2 : ℝ) ^ n := by
  rcases eventually_moment_root_le_mul_of_rootLimsup P hX with ⟨C, hC⟩
  let D : ℝ := max C 1
  have hD : 0 < D := zero_lt_one.trans_le (le_max_right C 1)
  refine exists_pos_eventually_scaled_moment_le_half_pow_of_root_bound P hD ?_
  filter_upwards [hC] with n hn
  exact ⟨hn.1, hn.2.trans (mul_le_mul_of_nonneg_right (le_max_left C 1) (Nat.cast_nonneg n))⟩

/-- An eventual geometric majorant gives summability of the scaled absolute moments. -/
private theorem summable_scaled_abs_moments_of_eventually_le_half_pow
    (P : Measure Ω) {X : Ω → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (htail : ∀ᶠ n : ℕ in Filter.atTop,
      t ^ n * moment (fun ω ↦ |X ω|) n P / n.factorial ≤ (1 / 2 : ℝ) ^ n) :
    Summable (fun n : ℕ ↦ t ^ n * moment (fun ω ↦ |X ω|) n P / n.factorial) := by
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 htail
  have hgeom : Summable (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) := by
    exact summable_geometric_of_lt_one (by positivity) (by norm_num)
  have hgeomShift : Summable (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + N)) := by
    exact (_root_.summable_nat_add_iff N).2 hgeom
  have hcoeff_nonneg :
      ∀ n : ℕ, 0 ≤ t ^ n * moment (fun ω ↦ |X ω|) n P / n.factorial := by
    intro n
    exact div_nonneg (mul_nonneg (pow_nonneg ht _) (moment_abs_nonneg P n)) (by positivity)
  have htailSummable :
      Summable
        (fun n : ℕ ↦
          t ^ (n + N) * moment (fun ω ↦ |X ω|) (n + N) P / (n + N).factorial) := by
    -- Proof comment: compare the shifted tail directly against the geometric majorant `(1/2)^(n+N)`.
    refine Summable.of_nonneg_of_le (fun n ↦ hcoeff_nonneg (n + N)) ?_ hgeomShift
    intro n
    exact hN (n + N) (Nat.le_add_left N n)
  -- Proof comment: summability of a shifted tail is equivalent to summability of the full series.
  exact (_root_.summable_nat_add_iff N).1 htailSummable

/-- The geometric tail estimate packages into summability of the
exponential-series coefficients. -/
private theorem exists_pos_summable_abs_moment_series_of_rootLimsup
    (P : Measure Ω) [IsProbabilityMeasure P] {X : Ω → ℝ}
    (hX : HasFiniteAbsoluteMomentRootLimsup P X) :
    ∃ t : ℝ, 0 < t ∧
      Summable (fun n : ℕ ↦ t ^ n * moment (fun ω ↦ |X ω|) n P / n.factorial) := by
  rcases exists_pos_eventually_scaled_moment_le_half_pow P hX with
    ⟨t, ht, htail⟩
  exact ⟨t, ht, summable_scaled_abs_moments_of_eventually_le_half_pow P ht.le htail⟩

/-- The root-limit hypothesis yields summability of the scaled
absolute-moment exponential series. -/
private theorem exists_pos_summable_scaled_abs_moments
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : Measure.HasFiniteAbsoluteMomentRootLimit μ) :
    ∃ t : ℝ,
      0 < t ∧ Summable (fun n : ℕ ↦ t ^ n * moment (fun x : ℝ ↦ |x|) n μ / n.factorial) := by
  rcases eventuallyMomentRootLe_mul_of_hasFiniteAbsoluteMomentRootLimit μ hμ with
    ⟨D, hD_pos, hDtail⟩
  rcases exists_pos_eventually_scaled_moment_le_half_pow_of_root_bound
      (X := id) μ hD_pos hDtail with ⟨t, ht, htail⟩
  exact ⟨t, ht, summable_scaled_abs_moments_of_eventually_le_half_pow μ ht.le htail⟩

/-- The absolute exponential phase is its power series with scaled
absolute-power coefficients. -/
private theorem exp_mul_abs_eq_tsum_scaledAbsPowers (t x : ℝ) :
    Real.exp (t * |x|) = ∑' n : ℕ, (t ^ n / n.factorial) * |x| ^ n := by
  have hExp :
      Real.exp (t * |x|) = ∑' n : ℕ, (t * |x|) ^ n / n.factorial := by
    simpa [Real.exp_eq_exp_ℝ] using
      congrArg (fun f : ℝ → ℝ ↦ f (t * |x|))
        (NormedSpace.exp_eq_tsum_div :
          NormedSpace.exp = fun y : ℝ ↦ ∑' n : ℕ, y ^ n / n.factorial)
  refine hExp.trans ?_
  refine tsum_congr fun n ↦ ?_
  rw [mul_pow]
  ring

/-- Applying `ENNReal.ofReal` to the absolute exponential series keeps
the same coefficient shape because every term is nonnegative. -/
private theorem ennreal_ofReal_exp_mul_abs_eq_tsum_scaledAbsPowers (t x : ℝ) (ht : 0 ≤ t) :
    ENNReal.ofReal (Real.exp (t * |x|)) =
      ∑' n : ℕ, ENNReal.ofReal ((t ^ n / n.factorial) * |x| ^ n) := by
  rw [exp_mul_abs_eq_tsum_scaledAbsPowers]
  have hsum : Summable (fun n : ℕ ↦ (t ^ n / n.factorial) * |x| ^ n) := by
    -- Proof comment: this is the ordinary exponential series evaluated at `t * |x|`.
    refine (Real.summable_pow_div_factorial (t * |x|)).congr ?_
    intro n
    rw [mul_pow]
    ring
  rw [← ENNReal.ofReal_tsum_of_nonneg
    (fun n ↦
      mul_nonneg
        (div_nonneg (pow_nonneg ht _) (by positivity))
        (pow_nonneg (abs_nonneg x) _))
    hsum]

/-- Summability of the scaled absolute moments gives integrability of the absolute exponential. -/
private theorem integrable_exp_abs_of_summable_scaled_abs_moments
    (P : Measure Ω) {X : Ω → ℝ} (hX : Measurable X)
    (hmom : ∀ n : ℕ, Integrable (fun ω ↦ |X ω| ^ n) P) {t : ℝ} (ht : 0 < t)
    (hsum : Summable (fun n : ℕ ↦ t ^ n * moment (fun ω ↦ |X ω|) n P / n.factorial)) :
    Integrable (fun ω ↦ Real.exp (t * |X ω|)) P := by
  have hXabs : Measurable (fun ω ↦ |X ω|) := continuous_abs.measurable.comp hX
  have hterm_meas :
      ∀ n : ℕ, AEMeasurable (fun ω ↦ ENNReal.ofReal ((t ^ n / n.factorial) * |X ω| ^ n)) P := by
    intro n
    -- Proof comment: measurability comes from `X`, then `ENNReal.ofReal` preserves it.
    exact ((hXabs.pow_const n).const_mul (t ^ n / n.factorial)).ennreal_ofReal.aemeasurable
  have hcoeff_nonneg :
      ∀ n : ℕ, 0 ≤ t ^ n * moment (fun ω ↦ |X ω|) n P / n.factorial := by
    intro n
    exact
      div_nonneg
        (mul_nonneg (pow_nonneg ht.le _) (moment_abs_nonneg P n))
        (by positivity)
  have hterm_lintegral :
      ∀ n : ℕ,
        ∫⁻ ω, ENNReal.ofReal ((t ^ n / n.factorial) * |X ω| ^ n) ∂P =
          ENNReal.ofReal (t ^ n * moment (fun ω ↦ |X ω|) n P / n.factorial) := by
    intro n
    have hterm_nonneg :
        0 ≤ᵐ[P] fun ω ↦ (t ^ n / n.factorial) * |X ω| ^ n := by
      filter_upwards with ω
      exact
        mul_nonneg
          (div_nonneg (pow_nonneg ht.le _) (by positivity))
          (pow_nonneg (abs_nonneg (X ω)) _)
    have hterm_int :
        Integrable (fun ω ↦ (t ^ n / n.factorial) * |X ω| ^ n) P :=
      (hmom n).const_mul (t ^ n / n.factorial)
    -- Proof comment: identify each nonnegative series term with its scaled absolute moment.
    calc
      ∫⁻ ω, ENNReal.ofReal ((t ^ n / n.factorial) * |X ω| ^ n) ∂P =
          ENNReal.ofReal (∫ ω, (t ^ n / n.factorial) * |X ω| ^ n ∂P) := by
            exact
              (MeasureTheory.ofReal_integral_eq_lintegral_ofReal hterm_int
                hterm_nonneg).symm
      _ = ENNReal.ofReal
            (t ^ n * moment (fun ω ↦ |X ω|) n P / n.factorial) := by
            rw [integral_scaled_abs_pow_eq_scaled_moment_fun P t n]
  have hseries_lt_top :
      ∫⁻ ω, ∑' n : ℕ, ENNReal.ofReal ((t ^ n / n.factorial) * |X ω| ^ n) ∂P < ⊤ := by
    -- Proof comment: exchange the lower integral and the nonnegative exponential series.
    calc
      ∫⁻ ω, ∑' n : ℕ, ENNReal.ofReal ((t ^ n / n.factorial) * |X ω| ^ n) ∂P =
          ∑' n : ℕ, ∫⁻ ω, ENNReal.ofReal ((t ^ n / n.factorial) * |X ω| ^ n) ∂P := by
        rw [MeasureTheory.lintegral_tsum hterm_meas]
      _ = ∑' n : ℕ, ENNReal.ofReal
            (t ^ n * moment (fun ω ↦ |X ω|) n P / n.factorial) := by
          refine tsum_congr fun n ↦ hterm_lintegral n
      _ = ENNReal.ofReal
            (∑' n : ℕ, t ^ n * moment (fun ω ↦ |X ω|) n P / n.factorial) := by
          symm
          exact ENNReal.ofReal_tsum_of_nonneg hcoeff_nonneg hsum
      _ < ⊤ := by
          exact ENNReal.ofReal_lt_top
  have hseries_eq :
      (fun ω ↦ ENNReal.ofReal (Real.exp (t * |X ω|))) =
        fun ω ↦ ∑' n : ℕ, ENNReal.ofReal ((t ^ n / n.factorial) * |X ω| ^ n) := by
    funext ω
    simpa using ennreal_ofReal_exp_mul_abs_eq_tsum_scaledAbsPowers t (X ω) ht.le
  have hlintegral_lt_top :
      ∫⁻ ω, ENNReal.ofReal (Real.exp (t * |X ω|)) ∂P < ⊤ := by
    -- Proof comment: rewrite the integrand using the exponential power-series identity.
    simpa [hseries_eq] using hseries_lt_top
  have hnonneg :
      0 ≤ᵐ[P] fun ω ↦ Real.exp (t * |X ω|) := by
    filter_upwards with ω
    exact (Real.exp_pos _).le
  have hmeas : AEStronglyMeasurable (fun ω ↦ Real.exp (t * |X ω|)) P := by
    -- Proof comment: strong measurability follows from measurability of `X`, then composition
    -- with the continuous exponential map.
    exact
      (Real.continuous_exp.measurable.comp (hXabs.const_mul t)).aestronglyMeasurable
  exact
    (lintegral_ofReal_ne_top_iff_integrable hmeas hnonneg).1 (ne_of_lt hlintegral_lt_top)

/-- A real probability law whose normalized absolute-moment roots converge and whose absolute
moments are all finite has an absolute exponential moment at some positive rate. -/
theorem _root_.MeasureTheory.Measure.HasFiniteAbsoluteMomentRootLimit.exists_integrable_exp_abs
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : Measure.HasFiniteAbsoluteMomentRootLimit μ) :
    ∃ t : ℝ, 0 < t ∧ Integrable (fun x : ℝ ↦ Real.exp (t * |x|)) μ := by
  rcases exists_pos_summable_scaled_abs_moments μ hμ with ⟨t, ht, hsum⟩
  exact ⟨t, ht, integrable_exp_abs_of_summable_scaled_abs_moments μ measurable_id hμ.1 ht hsum⟩

/-- A real random variable with bounded normalized absolute-moment roots and finite absolute
moments has an absolute exponential moment at some positive rate under a probability measure. -/
theorem HasFiniteAbsoluteMomentRootLimsup.exists_integrable_exp_abs
    (P : Measure Ω) [IsProbabilityMeasure P] {X : Ω → ℝ}
    (hX : HasFiniteAbsoluteMomentRootLimsup P X) :
    ∃ t : ℝ, 0 < t ∧ Integrable (fun ω ↦ Real.exp (t * |X ω|)) P := by
  rcases exists_pos_summable_abs_moment_series_of_rootLimsup P hX with ⟨t, ht, hsum⟩
  exact ⟨t, ht, integrable_exp_abs_of_summable_scaled_abs_moments P hX.1 hX.2.1 ht hsum⟩

end ProbabilityTheory
