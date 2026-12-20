/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Data.PNat.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Algebra.Order.Group.Indicator
import ReasLib.Analysis.Fourier.Sawtooth

/-!
# The Fourier cosine series of an interval indicator

For `0 < t < 1`, the cosine series for the indicator of `[0, t]` has
constant term `t` and positive-frequency coefficients
`2 sin(nπt) / (nπ)`. Rewriting each product of a sine and a cosine
as a sum of two sines gives pointwise convergence of the ordered
partial sums at `x ∈ (0, 1)` with `x ≠ t`.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 21.
-/

@[expose] public section

noncomputable section

open scoped Topology

namespace RealFourier

/-- The positive-frequency cosine mode in the half-range Fourier expansion of `1_[0,t]`. -/
def intervalIndicatorCosineMode (t x : ℝ) (n : ℕ+) : ℝ :=
  (2 * Real.sin ((n : ℝ) * Real.pi * t)) / ((n : ℝ) * Real.pi) *
    Real.cos ((n : ℝ) * Real.pi * x)

/-- The Fourier-cosine term sequence for the indicator of `[0, t]` on the unit interval.
The zeroth term is the constant mode `t`, and the positive terms come from
`intervalIndicatorCosineMode`. -/
def intervalIndicatorCosineTerm (t x : ℝ) : ℕ → ℝ
  | 0 => t
  | n + 1 => intervalIndicatorCosineMode t x ⟨n + 1, Nat.succ_pos _⟩

/-- The ordered partial sum of the Fourier-cosine series for `1_[0,t]`, including modes
`0` through `N`. -/
def intervalIndicatorCosinePartialSum (t x : ℝ) (N : ℕ) : ℝ :=
  Finset.sum (Finset.range (N + 1)) fun n ↦ intervalIndicatorCosineTerm t x n

/-- The zeroth cosine term equals the constant mode `t`. -/
@[simp] theorem intervalIndicatorCosineTerm_zero (t x : ℝ) :
    intervalIndicatorCosineTerm t x 0 = t :=
  rfl

/-- The cosine term at `n + 1` is the corresponding positive-frequency mode. -/
@[simp] theorem intervalIndicatorCosineTerm_succ_eq_mode (t x : ℝ) (n : ℕ) :
    intervalIndicatorCosineTerm t x (n + 1) =
      intervalIndicatorCosineMode t x ⟨n + 1, Nat.succ_pos _⟩ :=
  rfl

/-- The positive Fourier modes of `intervalIndicatorCosineTerm` are the cosine coefficients
`2 sin((n + 1)π t) / ((n + 1)π)`. -/
theorem intervalIndicatorCosineTerm_succ (t x : ℝ) (n : ℕ) :
    intervalIndicatorCosineTerm t x (n + 1) =
      (2 * Real.sin ((n + 1 : ℝ) * Real.pi * t)) / ((n + 1 : ℝ) * Real.pi) *
        Real.cos ((n + 1 : ℝ) * Real.pi * x) := by
  simp [intervalIndicatorCosineMode]

/-- Each positive cosine Fourier mode splits into the sum of two sine
terms with arguments `t + x` and `t - x`. -/
private theorem intervalIndicatorCosineTerm_succ_eq_sine_pair (t x : ℝ) (n : ℕ) :
    intervalIndicatorCosineTerm t x (n + 1) =
      Real.sin ((n + 1 : ℝ) * Real.pi * (t + x)) / ((n + 1 : ℝ) * Real.pi) +
        Real.sin ((n + 1 : ℝ) * Real.pi * (t - x)) / ((n + 1 : ℝ) * Real.pi) := by
  -- Rewrite the cosine coefficient with the product-to-sum identity and package the two angles as
  -- `(t + x)` and `(t - x)`.
  calc
    intervalIndicatorCosineTerm t x (n + 1)
        = (2 * Real.sin ((n + 1 : ℝ) * Real.pi * t) * Real.cos ((n + 1 : ℝ) * Real.pi * x)) /
            ((n + 1 : ℝ) * Real.pi) := by
              rw [intervalIndicatorCosineTerm_succ]
              ring
    _ =
        (Real.sin (((n + 1 : ℝ) * Real.pi * t) + ((n + 1 : ℝ) * Real.pi * x)) +
            Real.sin (((n + 1 : ℝ) * Real.pi * t) - ((n + 1 : ℝ) * Real.pi * x))) /
          ((n + 1 : ℝ) * Real.pi) := by
            rw [Real.two_mul_sin_mul_cos, add_comm]
    _ =
        Real.sin ((n + 1 : ℝ) * Real.pi * (t + x)) / ((n + 1 : ℝ) * Real.pi) +
          Real.sin ((n + 1 : ℝ) * Real.pi * (t - x)) / ((n + 1 : ℝ) * Real.pi) := by
            rw [add_div]
            congr 1 <;> ring_nf

/-- When `x < t`, the ordered partial sums of the positive-frequency
tail converge to `1 - t`. -/
private theorem tendsto_intervalIndicatorCosineTail_of_lt {t x : ℝ}
    (ht : t ∈ Set.Ioo 0 1) (hx : x ∈ Set.Ioo 0 1) (hxt : x < t) :
    Filter.Tendsto
      (fun N : ℕ ↦
        Finset.sum (Finset.range N) fun n ↦ intervalIndicatorCosineTerm t x (n + 1))
      Filter.atTop (nhds (1 - t)) := by
  -- The sine-pair decomposition turns the tail into two copies of the scalar sawtooth series.
  have htx_add : t + x ∈ Set.Ioo (0 : ℝ) 2 := by
    constructor <;> linarith [ht.1, ht.2, hx.1, hx.2]
  have htx_sub : t - x ∈ Set.Ioo (0 : ℝ) 2 := by
    constructor <;> linarith [ht.1, ht.2, hx.1, hx.2, hxt]
  have hplus := Real.tendsto_sawtooth_sine_partialSum htx_add
  have hminus := Real.tendsto_sawtooth_sine_partialSum htx_sub
  have hrewrite :
      (fun N : ℕ ↦
        ∑ n ∈ Finset.range N, intervalIndicatorCosineTerm t x (n + 1)) =
        (fun N : ℕ ↦
          (∑ n ∈ Finset.range N,
              Real.sin ((n + 1 : ℝ) * Real.pi * (t + x)) / ((n + 1 : ℝ) * Real.pi)) +
            ∑ n ∈ Finset.range N,
              Real.sin ((n + 1 : ℝ) * Real.pi * (t - x)) / ((n + 1 : ℝ) * Real.pi)) := by
    funext N
    simp_rw [intervalIndicatorCosineTerm_succ_eq_sine_pair]
    rw [Finset.sum_add_distrib]
  -- Add the two scalar limits and simplify the resulting affine expression.
  have hsum :
      Filter.Tendsto
        (fun N : ℕ ↦
          (∑ n ∈ Finset.range N,
              Real.sin ((n + 1 : ℝ) * Real.pi * (t + x)) / ((n + 1 : ℝ) * Real.pi)) +
            ∑ n ∈ Finset.range N,
              Real.sin ((n + 1 : ℝ) * Real.pi * (t - x)) / ((n + 1 : ℝ) * Real.pi))
        Filter.atTop
        (nhds (((1 - (t + x)) / 2) + ((1 - (t - x)) / 2))) :=
    hplus.add hminus
  rw [hrewrite]
  convert hsum using 1
  ring

/-- When `t < x`, the ordered partial sums of the positive-frequency
tail converge to `-t`. -/
private theorem tendsto_intervalIndicatorCosineTail_of_gt {t x : ℝ}
    (ht : t ∈ Set.Ioo 0 1) (hx : x ∈ Set.Ioo 0 1) (hxt : t < x) :
    Filter.Tendsto
      (fun N : ℕ ↦
        Finset.sum (Finset.range N) fun n ↦ intervalIndicatorCosineTerm t x (n + 1))
      Filter.atTop (nhds (-t)) := by
  -- The second sine term has negative argument, so rewrite it using `sin (-u) = -sin u`.
  have htx_add : t + x ∈ Set.Ioo (0 : ℝ) 2 := by
    constructor <;> linarith [ht.1, ht.2, hx.1, hx.2]
  have hxt_sub : x - t ∈ Set.Ioo (0 : ℝ) 2 := by
    constructor <;> linarith [ht.1, ht.2, hx.1, hx.2, hxt]
  have hplus := Real.tendsto_sawtooth_sine_partialSum htx_add
  have hminus :
      Filter.Tendsto
        (fun N : ℕ ↦
          ∑ n ∈ Finset.range N,
            -(Real.sin ((n + 1 : ℝ) * Real.pi * (x - t)) / ((n + 1 : ℝ) * Real.pi)))
        Filter.atTop (nhds (-((1 - (x - t)) / 2))) := by
    simpa [Finset.sum_neg_distrib] using (Real.tendsto_sawtooth_sine_partialSum hxt_sub).neg
  -- After the sign change, the two sawtooth limits collapse to `-t`.
  have hsum :
      Filter.Tendsto
        (fun N : ℕ ↦
          (∑ n ∈ Finset.range N,
              Real.sin ((n + 1 : ℝ) * Real.pi * (t + x)) / ((n + 1 : ℝ) * Real.pi)) +
            ∑ n ∈ Finset.range N,
              -(Real.sin ((n + 1 : ℝ) * Real.pi * (x - t)) / ((n + 1 : ℝ) * Real.pi)))
        Filter.atTop
        (nhds (((1 - (t + x)) / 2) + -((1 - (x - t)) / 2))) :=
    hplus.add hminus
  have hrewrite :
      (fun N : ℕ ↦
        ∑ n ∈ Finset.range N, intervalIndicatorCosineTerm t x (n + 1)) =
        (fun N : ℕ ↦
          (∑ n ∈ Finset.range N,
              Real.sin ((n + 1 : ℝ) * Real.pi * (t + x)) / ((n + 1 : ℝ) * Real.pi)) +
            ∑ n ∈ Finset.range N,
              -(Real.sin ((n + 1 : ℝ) * Real.pi * (x - t)) / ((n + 1 : ℝ) * Real.pi))) := by
    funext N
    simp_rw [intervalIndicatorCosineTerm_succ_eq_sine_pair]
    rw [Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl ?_
    intro n hn
    rw [show ((n + 1 : ℝ) * Real.pi * (t - x)) = -((n + 1 : ℝ) * Real.pi * (x - t)) by ring,
      Real.sin_neg]
    ring
  rw [hrewrite]
  convert hsum using 1
  ring

/-- For `t ∈ (0, 1)` and `x ∈ (0, 1) \ {t}`, the ordered partial sums of the
Fourier-cosine series with zeroth term `t` and coefficients `2 sin(nπ t) / (nπ)` converge to the
indicator of `[0, t]` at `x`. -/
theorem tendsto_intervalIndicatorCosinePartialSum {t x : ℝ}
    (ht : t ∈ Set.Ioo 0 1) (hx : x ∈ Set.Ioo 0 1) (hxt : x ≠ t) :
    Filter.Tendsto (intervalIndicatorCosinePartialSum t x) Filter.atTop
      (nhds ((Set.Icc 0 t).indicator (fun _ ↦ (1 : ℝ)) x)) := by
  -- Split the ordered partial sums into the constant zeroth mode `t` and the positive-frequency
  -- tail, then use the branch-specific tail limit depending on the order of `x` and `t`.
  have hsplit :
      intervalIndicatorCosinePartialSum t x =
        fun N ↦
          t + ∑ n ∈ Finset.range N, intervalIndicatorCosineTerm t x (n + 1) := by
    funext N
    rw [intervalIndicatorCosinePartialSum, Finset.sum_range_succ']
    simp [add_comm]
  rcases lt_or_gt_of_ne hxt with hlt | hgt
  · have htail := tendsto_intervalIndicatorCosineTail_of_lt ht hx hlt
    have hx_mem : x ∈ Set.Icc (0 : ℝ) t := ⟨hx.1.le, hlt.le⟩
    -- In the `x < t` branch, the indicator equals `1`.
    have hind :
        (Set.Icc (0 : ℝ) t).indicator (fun _ ↦ (1 : ℝ)) x = 1 := by
      rw [Set.indicator_of_mem hx_mem]
    rw [hsplit]
    convert (tendsto_const_nhds.add htail) using 1
    simp [hind]
  · have htail := tendsto_intervalIndicatorCosineTail_of_gt ht hx hgt
    have hx_not_mem : x ∉ Set.Icc (0 : ℝ) t := by
      intro hx_mem
      exact not_lt_of_ge hx_mem.2 hgt
    -- In the `t < x` branch, the indicator vanishes.
    have hind :
        (Set.Icc (0 : ℝ) t).indicator (fun _ ↦ (1 : ℝ)) x = 0 := by
      rw [Set.indicator_of_notMem hx_not_mem]
    rw [hsplit]
    convert (tendsto_const_nhds.add htail) using 1
    simp [hind]

end RealFourier
