/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Probability.Distributions.Stable
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import ReasLib.Analysis.Complex.LogLift
import ReasLib.MeasureTheory.Measure.CharacteristicFunction
import ReasLib.Probability.Convolution.Real
import ReasLib.Probability.InfiniteDivisibility.CharacteristicFunction
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Convex.Contractible
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Characteristic functions of stable laws

The characteristic function of a strictly stable real law is nonvanishing,
and its continuous logarithm, normalized at zero, inherits the stability
scaling. This gives a bound of order `|t|^α` for the difference from one near
the origin. If the stability index exceeds two, the law is the Dirac mass
at zero. The broad stability case uses symmetrization to cancel the centering
phase.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 16.
-/

public section

open Filter
open scoped Topology ComplexConjugate

namespace MeasureTheory.ProbabilityMeasure

variable {μ : ProbabilityMeasure ℝ} {α : ℝ}

/-- The characteristic function of a strictly stable law of index `α` satisfies
`φ(n^(1 / α) t) = φ(t)^n` for each positive integer `n`. -/
lemma IsStrictlyStableWithIndex.charFun_scaling
    (hμ : IsStrictlyStableWithIndex μ α) (n : ℕ+) (t : ℝ) :
    charFun (μ : Measure ℝ) (((n : ℝ) ^ (1 / α)) * t) =
      charFun (μ : Measure ℝ) t ^ (n : ℕ) := by
  -- Proof comment: evaluate the convolution-power identity at frequency `t`.
  have hchar :=
    congrArg (fun ν : ProbabilityMeasure ℝ ↦ charFun (ν : Measure ℝ) t) (hμ.scaling n)
  calc
    charFun (μ : Measure ℝ) (((n : ℝ) ^ (1 / α)) * t)
        = charFun (Measure.map (fun x : ℝ ↦ ((n : ℝ) ^ (1 / α)) * x) (μ : Measure ℝ)) t := by
            symm
            simpa using
              (MeasureTheory.charFun_map_mul
                (μ := (μ : Measure ℝ)) (((n : ℝ) ^ (1 / α))) t)
    _ = charFun ((μ ^ (n : ℕ) : ProbabilityMeasure ℝ) : Measure ℝ) t := by
          simpa [measurable_affineMap, zero_add] using hchar.symm
    _ = charFun (μ : Measure ℝ) t ^ (n : ℕ) := by
          simp [charFun_pow]

/-- Broad `α`-stability becomes strict `α`-stability after
symmetrization, because the centering phases cancel in the characteristic function. -/
lemma IsBroadlyStableWithIndex.symmetrizedLaw
    (hμ : IsBroadlyStableWithIndex μ α) :
    IsStrictlyStableWithIndex (μ.symmetrizedLaw) α := by
  obtain ⟨d, hd⟩ := hμ.exists_centering
  refine ⟨hμ.1, ?_, ?_⟩
  · -- Proof comment: a Dirac symmetrization would force the original law to be Dirac.
    intro x hσ
    rcases eq_diracProba_of_symmetrizedLaw_eq_diracProba (μ := μ) hσ with ⟨y, hy⟩
    exact hμ.2.1 y hy
  · intro n
    apply ProbabilityMeasure.toMeasure_injective
    apply Measure.ext_of_charFun
    funext t
    let scale : ℝ := (n : ℝ) ^ (1 / α)
    have hscale :
        charFun (μ : Measure ℝ) (scale * t) * Complex.exp (d n * t * Complex.I) =
          charFun (μ : Measure ℝ) t ^ (n : ℕ) := by
      -- Proof comment: evaluate the broad scaling identity at the frequency `t`.
      have hchar :=
        congrArg (fun ρ : ProbabilityMeasure ℝ ↦ charFun (ρ : Measure ℝ) t) (hd n)
      calc
        charFun (μ : Measure ℝ) (scale * t) * Complex.exp (d n * t * Complex.I)
            = charFun (Measure.map (fun x : ℝ ↦ scale * x + d n) (μ : Measure ℝ)) t := by
                simpa [scale] using (MeasureTheory.charFun_map_affine μ scale (d n) t).symm
        _ = charFun ((μ ^ (n : ℕ) : ProbabilityMeasure ℝ) : Measure ℝ) t := by
              simpa [measurable_affineMap, scale] using hchar.symm
        _ = charFun (μ : Measure ℝ) t ^ (n : ℕ) := by
              simp [charFun_pow]
    have hphase :
        Complex.exp (d n * t * Complex.I) *
          conj (Complex.exp (d n * t * Complex.I)) = 1 := by
      -- Proof comment: the broad centering phase has unit modulus, so it disappears after
      -- symmetrization.
      have hnorm :
          ‖Complex.exp (d n * t * Complex.I)‖ = 1 := by
        simpa [mul_assoc, mul_left_comm, mul_comm] using
          Complex.norm_exp_ofReal_mul_I (d n * t)
      calc
        Complex.exp (d n * t * Complex.I) *
            conj (Complex.exp (d n * t * Complex.I))
            = ‖Complex.exp (d n * t * Complex.I)‖ ^ 2 := by
                simpa using Complex.mul_conj' (Complex.exp (d n * t * Complex.I))
        _ = 1 := by
              rw [hnorm]
              norm_num
    have hsymmScale :
        charFun (μ.symmetrizedLaw : Measure ℝ) (scale * t) =
          charFun (μ.symmetrizedLaw : Measure ℝ) t ^ (n : ℕ) := by
      have hsq := congrArg (fun z : ℂ ↦ z * conj z) hscale
      calc
        charFun (μ.symmetrizedLaw : Measure ℝ) (scale * t)
            = charFun (μ : Measure ℝ) (scale * t) *
                conj (charFun (μ : Measure ℝ) (scale * t)) := by
                  rw [charFun_symmetrizedLaw]
        _ = (charFun (μ : Measure ℝ) (scale * t) *
              conj (charFun (μ : Measure ℝ) (scale * t))) *
              (Complex.exp (d n * t * Complex.I) *
                conj (Complex.exp (d n * t * Complex.I))) := by
                  rw [hphase, mul_one]
        _ = (charFun (μ : Measure ℝ) (scale * t) * Complex.exp (d n * t * Complex.I)) *
              conj (charFun (μ : Measure ℝ) (scale * t) *
                Complex.exp (d n * t * Complex.I)) := by
                  simp [mul_comm, mul_left_comm, mul_assoc]
        _ = charFun (μ : Measure ℝ) t ^ (n : ℕ) *
              conj (charFun (μ : Measure ℝ) t ^ (n : ℕ)) := by
                exact hsq
        _ = (charFun (μ : Measure ℝ) t *
              conj (charFun (μ : Measure ℝ) t)) ^ (n : ℕ) := by
              simp [← mul_pow]
        _ = charFun (μ.symmetrizedLaw : Measure ℝ) t ^ (n : ℕ) := by
              rw [charFun_symmetrizedLaw]
    -- Proof comment: the symmetrized scaling identity identifies the `n`th convolution power with
    -- the canonical zero-translation affine image.
    calc
      charFun (((μ.symmetrizedLaw) ^ (n : ℕ) : ProbabilityMeasure ℝ) : Measure ℝ) t
          = charFun (μ.symmetrizedLaw : Measure ℝ) t ^ (n : ℕ) := by
              simp [charFun_pow]
      _ = charFun (μ.symmetrizedLaw : Measure ℝ) (scale * t) := hsymmScale.symm
      _ = charFun
            ((μ.symmetrizedLaw.map (fun x : ℝ ↦ scale * x + 0) : ProbabilityMeasure ℝ)
              : Measure ℝ) t := by
            symm
            simpa only [ProbabilityMeasure.toMeasure_map, add_zero] using
              (MeasureTheory.charFun_map_mul
                (μ := (μ.symmetrizedLaw : Measure ℝ)) scale t)

/-- A strict scaling law forces the characteristic function to be
globally nonzero. -/
lemma IsStrictlyStableWithIndex.charFun_ne_zero
    (hμ : IsStrictlyStableWithIndex μ α) (t : ℝ) :
    charFun (μ : Measure ℝ) t ≠ 0 := by
  have hchar0 : charFun (μ : Measure ℝ) 0 = (1 : ℂ) := by
    simp
  have hnear :
      {u : ℝ | charFun (μ : Measure ℝ) u ∈ Metric.ball (1 : ℂ) (1 / 2)} ∈ 𝓝 (0 : ℝ) := by
    -- Proof comment: continuity at `0` gives a small neighborhood where `charFun μ` stays inside
    -- the radius-`1/2` ball around `1`, hence away from `0`.
    have hball : Metric.ball (1 : ℂ) (1 / 2) ∈ 𝓝 (charFun (μ : Measure ℝ) 0) := by
      simpa [hchar0] using Metric.ball_mem_nhds (1 : ℂ) (by norm_num : (0 : ℝ) < 1 / 2)
    exact (MeasureTheory.continuous_charFun (μ := (μ : Measure ℝ))).continuousAt.tendsto hball
  rcases Metric.mem_nhds_iff.mp hnear with ⟨ε, hεpos, hεsubset⟩
  have hsmall_nonzero :
      ∀ u : ℝ, |u| < ε → charFun (μ : Measure ℝ) u ≠ 0 := by
    intro u hu
    have huball : u ∈ Metric.ball (0 : ℝ) ε := by
      simpa [Metric.mem_ball, Real.dist_eq] using hu
    have hclose : charFun (μ : Measure ℝ) u ∈ Metric.ball (1 : ℂ) (1 / 2) := hεsubset huball
    intro hu_zero
    have hnorm : ‖(0 : ℂ) - 1‖ < (1 / 2 : ℝ) := by
      simpa [Metric.mem_ball, dist_eq_norm, hu_zero] using hclose
    norm_num at hnorm
  by_contra hzero
  obtain ⟨m, hm⟩ := exists_nat_gt ((|t| / ε) ^ α)
  have hmpos : 0 < m := by
    have hnonneg : 0 ≤ (|t| / ε) ^ α := by positivity
    exact Nat.cast_pos.mp (lt_of_le_of_lt hnonneg hm)
  let n : ℕ+ := ⟨m, hmpos⟩
  let scale : ℝ := (n : ℝ) ^ (1 / α)
  have hscale_pos : 0 < scale := by
    dsimp [scale]
    positivity
  have hsmall_scaled : |t / scale| < ε := by
    -- Proof comment: choose `n` so that the scaled-down frequency lands inside the nonvanishing
    -- neighborhood.
    have hroot :
        |t| / ε < scale := by
      dsimp [scale]
      simpa [one_div] using
        (Real.lt_rpow_inv_iff_of_pos (show 0 ≤ |t| / ε by positivity)
          (show 0 ≤ (n : ℝ) by positivity) hμ.1).2 (by simpa [n] using hm)
    have hmul : |t| < scale * ε := (div_lt_iff₀ hεpos).mp hroot
    have hdiv : |t| / scale < ε := (div_lt_iff₀ hscale_pos).2 (by simpa [mul_comm] using hmul)
    simpa [abs_div, abs_of_pos hscale_pos] using hdiv
  have hbase_ne : charFun (μ : Measure ℝ) (t / scale) ≠ 0 :=
    hsmall_nonzero (t / scale) hsmall_scaled
  have hscaled :
      charFun (μ : Measure ℝ) t =
        charFun (μ : Measure ℝ) (t / scale) ^ (n : ℕ) := by
    -- Proof comment: rewrite the exact scaling law at the scaled-down frequency.
    have hscale_mul : scale * (t / scale) = t := by
      field_simp [scale, hscale_pos.ne']
    have hscaled' :
        charFun (μ : Measure ℝ) (scale * (t / scale)) =
          charFun (μ : Measure ℝ) (t / scale) ^ (n : ℕ) := by
      simpa [scale] using IsStrictlyStableWithIndex.charFun_scaling hμ n (t / scale)
    rw [hscale_mul] at hscaled'
    exact hscaled'
  rw [hscaled] at hzero
  exact hbase_ne (eq_zero_of_pow_eq_zero hzero)

/-- The characteristic function of a strictly stable real law admits a continuous
logarithm on the real line with value zero at the origin. -/
lemma IsStrictlyStableWithIndex.exists_charFun_log_lift
    (hμ : IsStrictlyStableWithIndex μ α) :
    ∃ Ψ : C(ℝ, ℂ), Ψ 0 = 0 ∧
      ∀ t : ℝ, Complex.exp (Ψ t) = charFun (μ : Measure ℝ) t := by
  obtain ⟨Ψ, hΨ, _⟩ :=
    Complex.existsUnique_continuous_log_lift
      (MeasureTheory.continuous_charFun (μ := (μ : Measure ℝ)))
      (IsStrictlyStableWithIndex.charFun_ne_zero hμ) 0 0 (by simp)
  exact ⟨Ψ, hΨ.1, hΨ.2⟩

/-- Every continuous logarithm of a strictly stable characteristic function normalized
at zero scales by `n` when the frequency is multiplied by `n^(1 / α)`. -/
lemma IsStrictlyStableWithIndex.charFun_log_lift_scaling
    (hμ : IsStrictlyStableWithIndex μ α)
    {Ψ : C(ℝ, ℂ)}
    (hΨ0 : Ψ 0 = 0)
    (hΨexp : ∀ t : ℝ, Complex.exp (Ψ t) = charFun (μ : Measure ℝ) t)
    (n : ℕ+) (t : ℝ) :
    Ψ (((n : ℝ) ^ (1 / α)) * t) = (n : ℂ) * Ψ t := by
  let scale : ℝ := (n : ℝ) ^ (1 / α)
  let φn : ℝ → ℂ := fun s ↦ charFun (μ : Measure ℝ) (scale * s)
  have hφn_cont : Continuous φn :=
    (MeasureTheory.continuous_charFun (μ := (μ : Measure ℝ))).comp
      (continuous_const.mul continuous_id)
  have hφn_nonzero : ∀ s : ℝ, φn s ≠ 0 := by
    intro s
    exact IsStrictlyStableWithIndex.charFun_ne_zero hμ (scale * s)
  obtain ⟨Φ, _, hΦuniq⟩ :=
    Complex.existsUnique_continuous_log_lift hφn_cont hφn_nonzero 0 0 (by simp [φn, scale])
  let leftLift : C(ℝ, ℂ) :=
    ⟨fun s ↦ Ψ (scale * s), Ψ.continuous.comp (continuous_const.mul continuous_id)⟩
  have hleftLift : leftLift = Φ := by
    -- Proof comment: `s ↦ Ψ (scale * s)` is one lift of the rescaled characteristic function.
    apply hΦuniq
    constructor
    · simpa [leftLift, scale] using hΨ0
    · intro s
      simpa [leftLift, φn] using hΨexp (scale * s)
  let rightLift : C(ℝ, ℂ) :=
    ⟨fun s ↦ (n : ℂ) * Ψ s, continuous_const.mul Ψ.continuous⟩
  have hrightLift : rightLift = Φ := by
    -- Proof comment: `s ↦ n Ψ(s)` is the competing lift, and the strict scaling identity shows
    -- it exponentiates to the same target function.
    apply hΦuniq
    constructor
    · simp [rightLift, hΨ0]
    · intro s
      calc
        Complex.exp ((n : ℂ) * Ψ s)
            = Complex.exp (Ψ s) ^ (n : ℕ) := by
                simpa [mul_comm] using (Complex.exp_nat_mul (Ψ s) (n : ℕ))
        _ = charFun (μ : Measure ℝ) (scale * s) := by
              rw [hΨexp, IsStrictlyStableWithIndex.charFun_scaling hμ n s]
        _ = φn s := rfl
  have hcomp :=
    congrArg (fun f : C(ℝ, ℂ) ↦ f t) (hleftLift.trans hrightLift.symm)
  simpa [leftLift, rightLift, scale] using hcomp

/-- For `0 < |t| < δ` and `α > 0`, the ceiling of `(δ / |t|)^α` provides a positive
integer scale that places the scaled frequency in `[δ, 2^(1 / α) δ)` and bounds
its reciprocal by `δ^(-α) * |t|^α`. -/
private lemma exists_scale_index_mem_small_shell
    (hα : 0 < α) {δ : ℝ} (hδ : 0 < δ) {t : ℝ}
    (ht : 0 < |t|) (htlt : |t| < δ) :
    ∃ n : ℕ+, δ ≤ ((n : ℝ) ^ (1 / α)) * |t| ∧
      ((n : ℝ) ^ (1 / α)) * |t| < ((2 : ℝ) ^ (1 / α)) * δ ∧
      (n : ℝ)⁻¹ ≤ δ ^ (-α) * Real.rpow |t| α := by
  let x : ℝ := Real.rpow (δ / |t|) α
  have hquot_gt : 1 < δ / |t| := by
    exact (one_lt_div ht).2 htlt
  have hx_one : 1 < x := by
    simpa [x] using Real.one_lt_rpow hquot_gt hα
  let nNat : ℕ := Nat.ceil x
  have hnNat_pos : 0 < nNat := Nat.ceil_pos.mpr (lt_trans zero_lt_one hx_one)
  let n : ℕ+ := ⟨nNat, hnNat_pos⟩
  have hceil_lower : x ≤ (n : ℝ) := by
    exact_mod_cast Nat.le_ceil x
  have hceil_upper : (n : ℝ) < x + 1 := by
    exact_mod_cast Nat.ceil_lt_add_one (show 0 ≤ x by positivity)
  have hceil_upper' : (n : ℝ) < 2 * x := by
    have hx_ge_one : (1 : ℝ) ≤ x := le_of_lt hx_one
    linarith
  have hroot_lower :
      δ / |t| ≤ (n : ℝ) ^ (1 / α) := by
    have hpow :=
      Real.rpow_le_rpow (show 0 ≤ x by positivity) hceil_lower
        (show 0 ≤ 1 / α by positivity)
    have hx_root : x ^ (1 / α) = δ / |t| := by
      dsimp [x]
      simpa [one_div] using
        (Real.rpow_rpow_inv (show 0 ≤ δ / |t| by positivity) hα.ne')
    rwa [hx_root] at hpow
  have hroot_upper :
      (n : ℝ) ^ (1 / α) <
        ((2 : ℝ) ^ (1 / α)) * (δ / |t|) := by
    have htmp :
        (n : ℝ) ^ (1 / α) < (2 * x) ^ (1 / α) := by
      exact Real.rpow_lt_rpow (show 0 ≤ (n : ℝ) by positivity) hceil_upper'
        (show 0 < 1 / α by positivity)
    have hrewrite :
        (2 * x) ^ (1 / α) = ((2 : ℝ) ^ (1 / α)) * (δ / |t|) := by
      dsimp [x]
      rw [Real.mul_rpow (by positivity) (by positivity)]
      simpa [one_div] using
        congrArg (fun r : ℝ ↦ ((2 : ℝ) ^ (1 / α)) * r)
          (Real.rpow_rpow_inv (show 0 ≤ δ / |t| by positivity) hα.ne')
    rw [hrewrite] at htmp
    exact htmp
  refine ⟨n, ?_, ?_, ?_⟩
  · -- Proof comment: multiply the scaled lower bound by `|t|`.
    calc
      δ = (δ / |t|) * |t| := by field_simp [ht.ne']
      _ ≤ ((n : ℝ) ^ (1 / α)) * |t| := by gcongr
  · -- Proof comment: the ceiling upper bound yields the strict upper shell constraint.
    have hmul := mul_lt_mul_of_pos_right hroot_upper ht
    calc
      ((n : ℝ) ^ (1 / α)) * |t| < (((2 : ℝ) ^ (1 / α)) * (δ / |t|)) * |t| := hmul
      _ = ((2 : ℝ) ^ (1 / α)) * δ := by field_simp [ht.ne', mul_assoc]
  · -- Proof comment: invert the ceiling lower bound and rewrite the inverse shell scale as the
    -- target `δ^{-α} |t|^α`.
    have hInv : (n : ℝ)⁻¹ ≤ x⁻¹ := by
      simpa [one_div] using one_div_le_one_div_of_le (show 0 < x by linarith) hceil_lower
    calc
      (n : ℝ)⁻¹ ≤ x⁻¹ := hInv
      _ = δ ^ (-α) * Real.rpow |t| α := by
            dsimp [x]
            rw [← Real.rpow_neg (show 0 ≤ δ / |t| by positivity)]
            rw [Real.div_rpow hδ.le (abs_nonneg t) (-α)]
            rw [div_eq_mul_inv, Real.rpow_neg (abs_nonneg t)]
            rw [inv_inv]

/-- If a real probability law is strictly stable with index `α`, then its
characteristic function satisfies `|φ(t) - 1| ≤ C |t|^α` for all sufficiently small `t`. -/
theorem IsStrictlyStableWithIndex.charFun_bound
    (hμ : IsStrictlyStableWithIndex μ α) :
    ∃ C > 0, ∃ δ > 0, ∀ t : ℝ, |t| < δ →
      ‖charFun (μ : Measure ℝ) t - 1‖ ≤ C * Real.rpow |t| α := by
  obtain ⟨Ψ, hΨ0, hΨexp⟩ := IsStrictlyStableWithIndex.exists_charFun_log_lift hμ
  let R : ℝ := (2 : ℝ) ^ (1 / α)
  have hR_pos : 0 < R := by
    dsimp [R]
    positivity
  have hΨnear :
      {u : ℝ | Ψ u ∈ Metric.ball (0 : ℂ) (1 / 2)} ∈ 𝓝 (0 : ℝ) := by
    -- Proof comment: continuity of the logarithmic lift gives a neighborhood where the lift is
    -- small enough for the first-order exponential estimate.
    have hball : Metric.ball (0 : ℂ) (1 / 2) ∈ 𝓝 (Ψ 0) := by
      simpa [hΨ0] using Metric.ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1 / 2)
    exact Ψ.continuous.continuousAt.tendsto hball
  rcases Metric.mem_nhds_iff.mp hΨnear with ⟨ρ, hρpos, hρsubset⟩
  let δ : ℝ := ρ / R
  have hδpos : 0 < δ := by
    dsimp [δ]
    positivity
  refine ⟨δ ^ (-α), by positivity, δ, hδpos, ?_⟩
  intro t ht
  by_cases ht0 : t = 0
  · -- Proof comment: the origin is immediate from `charFun μ 0 = 1`.
    subst ht0
    simp [MeasureTheory.charFun_zero, Real.zero_rpow hμ.1.ne']
  · have htabs_pos : 0 < |t| := abs_pos.mpr ht0
    obtain ⟨n, hshell_lower, hshell_upper, hInv⟩ :=
      exists_scale_index_mem_small_shell hμ.1 hδpos htabs_pos ht
    let scale : ℝ := (n : ℝ) ^ (1 / α)
    have hscale_pos : 0 < scale := by
      dsimp [scale]
      positivity
    have hscaled_small : |scale * t| < ρ := by
      have hRδ : R * δ = ρ := by
        dsimp [δ]
        field_simp [hR_pos.ne']
      calc
        |scale * t| = scale * |t| := by
          rw [abs_mul, abs_of_pos hscale_pos]
        _ < R * δ := by
              simpa [scale, R] using hshell_upper
        _ = ρ := hRδ
    have hscaled_ball : scale * t ∈ Metric.ball (0 : ℝ) ρ := by
      simpa [Metric.mem_ball, Real.dist_eq] using hscaled_small
    have hΨscaled : ‖Ψ (scale * t)‖ < (1 / 2 : ℝ) := by
      have hball : Ψ (scale * t) ∈ Metric.ball (0 : ℂ) (1 / 2) := hρsubset hscaled_ball
      simpa [Metric.mem_ball, dist_eq_norm] using hball
    have hlift := IsStrictlyStableWithIndex.charFun_log_lift_scaling hμ hΨ0 hΨexp n t
    have hΨt :
        ‖Ψ t‖ ≤ ((1 / 2 : ℝ) / (n : ℝ)) := by
      have hmul :
          (n : ℝ) * ‖Ψ t‖ = ‖Ψ (scale * t)‖ := by
        calc
          (n : ℝ) * ‖Ψ t‖ = ‖((n : ℂ) * Ψ t)‖ := by
            rw [norm_mul, Complex.norm_natCast]
          _ = ‖Ψ (scale * t)‖ := by
                rw [← hlift]
      have hmul_le : (n : ℝ) * ‖Ψ t‖ ≤ (1 / 2 : ℝ) := by
        rw [hmul]
        exact le_of_lt hΨscaled
      exact (le_div_iff₀ (by positivity : 0 < (n : ℝ))).2 (by
        simpa [mul_assoc, mul_left_comm, mul_comm] using hmul_le)
    have hΨt_le_one : ‖Ψ t‖ ≤ 1 := by
      have hhalf : ((1 / 2 : ℝ) / (n : ℝ)) ≤ 1 / 2 := by
        have hnpos : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast n.pos
        exact (div_le_iff₀ (by positivity : 0 < (n : ℝ))).2 (by nlinarith)
      have honehalf : (1 / 2 : ℝ) ≤ 1 := by norm_num
      exact le_trans hΨt (hhalf.trans honehalf)
    have hExpDiff :
        ‖charFun (μ : Measure ℝ) t - 1‖ ≤ (n : ℝ)⁻¹ := by
      calc
        ‖charFun (μ : Measure ℝ) t - 1‖ = ‖Complex.exp (Ψ t) - 1‖ := by
          rw [← hΨexp t]
        _ = ‖Ψ t + (Complex.exp (Ψ t) - 1 - Ψ t)‖ := by ring_nf
        _ ≤ ‖Ψ t‖ + ‖Complex.exp (Ψ t) - 1 - Ψ t‖ := norm_add_le _ _
        _ ≤ ‖Ψ t‖ + ‖Ψ t‖ ^ 2 := by
              gcongr
              exact Complex.norm_exp_sub_one_sub_id_le hΨt_le_one
        _ ≤ 2 * ‖Ψ t‖ := by
              have hsquare_le : ‖Ψ t‖ ^ 2 ≤ ‖Ψ t‖ := by
                simpa [pow_two] using mul_le_mul_of_nonneg_left hΨt_le_one (norm_nonneg _)
              linarith
        _ ≤ 2 * (((1 / 2 : ℝ) / (n : ℝ))) := by
              gcongr
        _ = (n : ℝ)⁻¹ := by
              field_simp [show (0 : ℝ) ≠ (n : ℝ) by positivity]
    exact le_trans hExpDiff hInv

/-- A strictly stable real probability law with index `α > 2` is
necessarily the Dirac mass at `0`. -/
theorem IsStrictlyStableWithIndex.eq_dirac_zero_of_two_lt
    (hμ : IsStrictlyStableWithIndex μ α) (hα : 2 < α) :
    (μ : Measure ℝ) = Measure.dirac 0 := by
  -- An index above two makes the characteristic-function defect flatter than quadratic.
  rcases IsStrictlyStableWithIndex.charFun_bound hμ with
    ⟨C, hC, δ, hδ, hbound⟩
  exact eq_dirac_zero_of_charFun_flat hα ⟨C, hC, δ, hδ, hbound⟩

/-- A broadly stable real probability law with index `α > 2` is
necessarily the Dirac mass at `0`. -/
theorem IsBroadlyStableWithIndex.eq_dirac_zero_of_two_lt
    (hμ : IsBroadlyStableWithIndex μ α) (hα : 2 < α) :
    (μ : Measure ℝ) = Measure.dirac 0 := by
  -- Symmetrization cancels the centering phase and produces a strictly stable law.
  have hσ : IsStrictlyStableWithIndex (μ.symmetrizedLaw) α :=
    IsBroadlyStableWithIndex.symmetrizedLaw hμ
  have hσdirac :
      (μ.symmetrizedLaw : Measure ℝ) = Measure.dirac 0 :=
    IsStrictlyStableWithIndex.eq_dirac_zero_of_two_lt hσ hα
  have hσdiracProba : μ.symmetrizedLaw = diracProba 0 := by
    -- Proof comment: convert the measure-level Dirac conclusion back to the probability-law
    -- owner so the symmetrization helper applies directly.
    apply ProbabilityMeasure.toMeasure_injective
    simpa [ProbabilityMeasure.symmetrizedLaw, MeasureTheory.diracProba] using hσdirac
  rcases eq_diracProba_of_symmetrizedLaw_eq_diracProba (μ := μ) hσdiracProba with ⟨b, hb⟩
  exact (hμ.2.1 b hb).elim

end MeasureTheory.ProbabilityMeasure
