/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Probability.ConvolutionSemigroup
import ReasLib.Topology.NNReal
import Mathlib.MeasureTheory.Measure.Portmanteau

/-!
# Nonnegative convolution semigroups

For a continuous real convolution semigroup, a single strictly positive-time
law concentrated on the nonnegative half-line forces every marginal to be
concentrated there. The support condition propagates through convolution
and halving of time, then passes to weak limits along right dyadic
approximations.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course* (2020), Chapter 14.
-/

open Filter MeasureTheory
open scoped MeasureTheory Topology

namespace IsContinuousConvolutionSemigroup

/-- Convolving two probability measures on `ℝ` that are supported in
`[0, ∞)` again yields a probability measure supported in `[0, ∞)`. -/
private lemma measureIioZero_mul (μ ν : ProbabilityMeasure ℝ)
    (hμ : (μ : Measure ℝ) (Set.Iio 0) = 0)
    (hν : (ν : Measure ℝ) (Set.Iio 0) = 0) :
    (((μ * ν : ProbabilityMeasure ℝ) : Measure ℝ) (Set.Iio 0) = 0) := by
  -- Proof comment: rewrite convolution as the pushforward of the product measure under addition,
  -- then `x + y < 0` forces at least one coordinate to lie in `(-∞, 0)`.
  rw [ProbabilityMeasure.toMeasure_mul, Measure.conv,
    Measure.map_apply measurable_add measurableSet_Iio]
  have hsubset :
      (fun p : ℝ × ℝ ↦ p.1 + p.2) ⁻¹' Set.Iio 0 ⊆
        (Set.Iio 0 ×ˢ (Set.univ : Set ℝ)) ∪ ((Set.univ : Set ℝ) ×ˢ Set.Iio 0) := by
    intro z hz
    rcases z with ⟨x, y⟩
    simp only [Set.mem_preimage, Set.mem_Iio, Set.mem_union, Set.mem_prod, Set.mem_univ,
      true_and, and_true] at hz ⊢
    by_cases hx : x < 0
    · exact Or.inl hx
    · exact Or.inr (lt_of_not_ge fun hy ↦ (not_lt_of_ge (add_nonneg (le_of_not_gt hx) hy)) hz)
  have hleft :
      ((μ : Measure ℝ).prod (ν : Measure ℝ)) (Set.Iio 0 ×ˢ (Set.univ : Set ℝ)) = 0 := by
    rw [Measure.prod_prod]
    simp [hμ]
  have hright :
      ((μ : Measure ℝ).prod (ν : Measure ℝ)) ((Set.univ : Set ℝ) ×ˢ Set.Iio 0) = 0 := by
    rw [Measure.prod_prod]
    simp [hν]
  have hnull_union :
      ((μ : Measure ℝ).prod (ν : Measure ℝ))
        ((Set.Iio 0 ×ˢ (Set.univ : Set ℝ)) ∪ ((Set.univ : Set ℝ) ×ˢ Set.Iio 0)) = 0 := by
    refine le_antisymm ?_ bot_le
    refine le_trans (measure_union_le _ _) ?_
    simp [hleft, hright]
  exact measure_mono_null hsubset hnull_union

/-- If the self-convolution `μ * μ` gives no mass to `(-∞, 0)`, then
`μ` already gives no mass to `(-∞, 0)`. -/
private lemma measureIioZero_of_selfMul_measureIioZero (μ : ProbabilityMeasure ℝ)
    (hμ :
      (((μ * μ : ProbabilityMeasure ℝ) : Measure ℝ) (Set.Iio 0) = 0)) :
    (μ : Measure ℝ) (Set.Iio 0) = 0 := by
  -- Proof comment: the negative rectangle `(-∞, 0) × (-∞, 0)` maps into `(-∞, 0)` under
  -- addition, so vanishing of the convolved mass forces the square of the negative mass to be `0`.
  rw [ProbabilityMeasure.toMeasure_mul, Measure.conv,
    Measure.map_apply measurable_add measurableSet_Iio] at hμ
  have hrect :
      ((μ : Measure ℝ).prod (μ : Measure ℝ)) (Set.Iio 0 ×ˢ Set.Iio 0) = 0 := by
    refine measure_mono_null ?_ hμ
    intro z hz
    rcases z with ⟨x, y⟩
    simp only [Set.mem_preimage, Set.mem_Iio, Set.mem_prod] at hz ⊢
    exact add_neg hz.1 hz.2
  have hsquare :
      (μ : Measure ℝ) (Set.Iio 0) * (μ : Measure ℝ) (Set.Iio 0) = 0 := by
    simpa [Measure.prod_prod] using hrect
  rcases mul_eq_zero.mp hsquare with hzero | hzero
  · exact hzero
  · exact hzero

/-- A continuous convolution semigroup is right-continuous at every
time. -/
private lemma tendsto_add_right {ν : NNReal → ProbabilityMeasure ℝ}
    [IsContinuousConvolutionSemigroup ν] (t : NNReal) :
    Tendsto (fun u : NNReal ↦ ν (t + u)) (𝓝 0) (𝓝 (ν t)) := by
  -- Proof comment: write `ν (t + u)` as `ν t * ν u` and use that `ν u → δ₀` as `u → 0`.
  have hpair :
      Tendsto (fun u : NNReal ↦ (ν t, ν u)) (𝓝 0)
        (𝓝 (ν t, diracProba (0 : ℝ))) := by
    exact tendsto_const_nhds.prodMk_nhds (IsContinuousConvolutionSemigroup.tendsto_zero (ν := ν))
  have hmul :
      Tendsto (fun u : NNReal ↦ ν t * ν u) (𝓝 0)
        (𝓝 (ν t * diracProba (0 : ℝ))) :=
    (ProbabilityMeasure.continuous_mul (α := ℝ)).continuousAt.tendsto.comp hpair
  have hconv :
      Tendsto (fun u : NNReal ↦ ν (t + u)) (𝓝 0) (𝓝 (ν t * diracProba (0 : ℝ))) := by
    simpa only [Function.comp_def, IsConvolutionSemigroup.convolution_eq] using hmul
  have hlimit : ν t * diracProba (0 : ℝ) = ν t := by
    rw [← ProbabilityMeasure.one_eq_diracProba, mul_one]
  simpa [hlimit] using hconv

end IsContinuousConvolutionSemigroup

namespace IsNonnegativeConvolutionSemigroup

open NNReal

/-- A continuous real convolution semigroup is nonnegative if some strictly positive-time
marginal gives zero mass to the negative half-line `(-∞, 0)`. -/
-- Proof sketch: use the convolution semigroup property to propagate the support condition from one
-- positive time to its rational subdivisions and multiples, then combine continuity at `0` with
-- weak convergence to extend the zero-mass property on `(-∞, 0)` to every time `t ≥ 0`.
public theorem of_exists_pos_measure_Iio_zero
    (ν : NNReal → ProbabilityMeasure ℝ)
    [IsContinuousConvolutionSemigroup ν]
    (h_nonneg_time : ∃ t > 0, (ν t : Measure ℝ) (Set.Iio 0) = 0) :
    IsNonnegativeConvolutionSemigroup ν := by
  -- Proof comment: define the good times by vanishing mass on `(-∞, 0)`, propagate that property
  -- through addition and halving, then approximate an arbitrary time from above by dyadic good
  -- times and pass to the limit using right continuity and Portmanteau.
  rcases h_nonneg_time with ⟨t0, ht0, ht0_zero⟩
  let good : NNReal → Prop := fun t ↦ (ν t : Measure ℝ) (Set.Iio 0) = 0
  have hgood_zero : good 0 := by
    -- Proof comment: the time-zero marginal is `δ₀`, so it has no mass on `(-∞, 0)`.
    change (ν 0 : Measure ℝ) (Set.Iio 0) = 0
    rw [IsContinuousConvolutionSemigroup.zero_eq_diracProba (ν := ν)]
    simp
  have hgood_add : ∀ {s t : NNReal}, good s → good t → good (s + t) := by
    intro s t hs ht
    -- Proof comment: convolution of two nonnegative laws remains nonnegative.
    change (ν (s + t) : Measure ℝ) (Set.Iio 0) = 0
    rw [IsConvolutionSemigroup.convolution_eq (ν := ν) s t]
    exact IsContinuousConvolutionSemigroup.measureIioZero_mul (ν s) (ν t) hs ht
  have hgood_half : ∀ {t : NNReal}, good t → good (t / 2) := by
    intro t ht
    -- Proof comment: if `ν t = ν (t / 2) * ν (t / 2)` has no negative mass, then neither does
    -- `ν (t / 2)`.
    have hhalf_eq : t / 2 + t / 2 = t := by
      exact_mod_cast add_halves (t : ℝ)
    have hconv :
        (((ν (t / 2) * ν (t / 2) : ProbabilityMeasure ℝ) : Measure ℝ) (Set.Iio 0) = 0) := by
      rw [← IsConvolutionSemigroup.convolution_eq (ν := ν) (t / 2) (t / 2), hhalf_eq]
      exact ht
    exact IsContinuousConvolutionSemigroup.measureIioZero_of_selfMul_measureIioZero
      (ν (t / 2)) hconv
  have hgood_natMul : ∀ {s : NNReal}, good s → ∀ m : ℕ, good ((m : NNReal) * s) := by
    intro s hs m
    induction m with
    | zero =>
        simpa using hgood_zero
    | succ m hm =>
        -- Proof comment: nat-multiples are built by one more addition of the base good time.
        simpa only [Nat.cast_succ, add_mul, one_mul] using hgood_add hm hs
  have hgood_dyadic : ∀ n : ℕ, good (t0 / (2 : NNReal) ^ n) := by
    intro n
    induction n with
    | zero =>
        simpa [good] using ht0_zero
    | succ n ih =>
        -- Proof comment: repeated halving propagates the support property to every dyadic mesh
        -- point below `t0`.
        simpa only [pow_succ, div_div] using
          hgood_half ih
  refine
    { toIsConvolutionSemigroup := inferInstance
      measure_Iio_zero := ?_ }
  intro t
  let ratio : NNReal := t / t0
  let approx : ℕ → NNReal := fun n ↦ dyadicRightApprox ratio n * t0
  have happrox_good : ∀ n : ℕ, good (approx n) := by
    intro n
    -- Proof comment: each approximation is a natural multiple of the dyadic mesh `t0 / 2^n`.
    simpa [good, approx, ratio, dyadicRightApprox, div_eq_mul_inv, mul_assoc, mul_left_comm,
      mul_comm] using
      (hgood_natMul (s := t0 / (2 : NNReal) ^ n) (hgood_dyadic n)
        (Nat.ceil ((ratio : ℝ) * (2 : ℝ) ^ n)))
  have hle_approx : ∀ n : ℕ, t ≤ approx n := by
    intro n
    -- Proof comment: the dyadic ceiling stays on the right of `t / t0`, and multiplying by the
    -- positive scale `t0` preserves the inequality.
    calc
      t = ratio * t0 := by
        simp [ratio, ht0.ne']
      _ ≤ dyadicRightApprox ratio n * t0 := by
        exact mul_le_mul_of_nonneg_right (le_dyadicRightApprox ratio n) ht0.le
      _ = approx n := rfl
  have happrox_tendsto : Tendsto approx atTop (𝓝 t) := by
    -- Proof comment: dyadic ceilings converge to the scaled ratio, so after multiplying by `t0`
    -- they converge back to `t`.
    have hratio :
        Tendsto (dyadicRightApprox ratio) atTop (𝓝 ratio) :=
      tendsto_dyadicRightApprox ratio
    have hscaled : Tendsto approx atTop (𝓝 (ratio * t0)) := hratio.mul_const t0
    simpa only [ratio, div_mul_cancel₀ _ ht0.ne'] using hscaled
  have hrem_tendsto : Tendsto (fun n : ℕ ↦ approx n - t) atTop (𝓝 (0 : NNReal)) := by
    -- Proof comment: each approximation lies to the right of `t`, so the remainders are genuine
    -- nonnegative errors and vanish because `approx n → t`.
    have happrox_real :
        Tendsto (fun n : ℕ ↦ ((approx n : NNReal) : ℝ)) atTop (𝓝 (t : ℝ)) :=
      (NNReal.tendsto_coe).mpr happrox_tendsto
    have hsub :
        Tendsto (fun n : ℕ ↦ ((approx n : NNReal) : ℝ) - (t : ℝ)) atTop (𝓝 (0 : ℝ)) := by
      simpa using
        happrox_real.sub
          (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (t : ℝ)) atTop (𝓝 (t : ℝ)))
    have hsub' :
        Tendsto (fun n : ℕ ↦ (((approx n - t : NNReal) : NNReal) : ℝ)) atTop (𝓝 (0 : ℝ)) := by
      convert hsub using 1
      ext n
      rw [NNReal.coe_sub (hle_approx n)]
    exact (NNReal.tendsto_coe).mp hsub'
  have hν_approx_tendsto : Tendsto (fun n : ℕ ↦ ν (approx n)) atTop (𝓝 (ν t)) := by
    -- Proof comment: write each approximation time as `t + (approx n - t)` and apply right
    -- continuity at `t`.
    have hright :
        Tendsto (fun n : ℕ ↦ ν (t + (approx n - t))) atTop (𝓝 (ν t)) :=
      (IsContinuousConvolutionSemigroup.tendsto_add_right (ν := ν) t).comp hrem_tendsto
    exact hright.congr' (Eventually.of_forall fun n ↦
      congrArg ν (add_tsub_cancel_of_le (hle_approx n)))
  have hport :
      (ν t : Measure ℝ) (Set.Iio 0) ≤ atTop.liminf
        (fun n : ℕ ↦ (ν (approx n) : Measure ℝ) (Set.Iio 0)) := by
    exact ProbabilityMeasure.le_liminf_measure_open_of_tendsto hν_approx_tendsto isOpen_Iio
  have hvalues :
      (fun n : ℕ ↦ (ν (approx n) : Measure ℝ) (Set.Iio 0)) = fun _ ↦ 0 := by
    funext n
    simpa [good] using happrox_good n
  exact le_antisymm (by simpa [hvalues] using hport) bot_le

end IsNonnegativeConvolutionSemigroup
