/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Tactic.Linarith

public import ReasLib.Analysis.Series.CauchyProduct
public import ReasLib.Analysis.Analytic.Subtype

/-!
# Products of real-analytic functions

The pointwise product of two real-valued functions on a subset of `ℝ` is real
analytic at each point where both functions are real analytic. Locally, one takes
the smaller of the two expansion radii and multiplies the series there.

When both functions have summable expansions about the same center on a common
open interval, their product is represented throughout that interval by the
Cauchy product. Its coefficient of degree `n` is the sum of `c k * d (n - k)`
over `0 ≤ k ≤ n`.
-/

@[expose] public section

/-- A power series summable throughout a centered interval is absolutely summable at each point of that interval. -/
private lemma SubtypePowerSeries.summable_abs_at
    {a r x : ℝ} (c : ℕ → ℝ)
    (hc :
      ∀ y (_hy : y ∈ Set.Ioo (a - r) (a + r)),
        Summable (fun n : ℕ => c n * (y - a) ^ n))
    (hx : x ∈ Set.Ioo (a - r) (a + r)) :
    Summable (fun n : ℕ => |c n * (x - a) ^ n|) := by
  have hs : Summable (fun n : ℕ => c n * (x - a) ^ n) := hc x hx
  have hsNorm : Summable (fun n : ℕ => ‖c n * (x - a) ^ n‖) := by
    simpa using hs.norm
  simpa [Real.norm_eq_abs] using hsNorm

/-- Two summable power-series representations on a centered interval multiply to the series with Cauchy-product coefficients at each point. -/
private lemma SubtypePowerSeries.pointwise_mul_eq_tsum
    {a r x : ℝ} (_hr : 0 < r)
    (f g : Set.Ioo (a - r) (a + r) → ℝ)
    (c d : ℕ → ℝ)
    (hf_series :
      ∀ y (hy : y ∈ Set.Ioo (a - r) (a + r)),
        Summable (fun n : ℕ => c n * (y - a) ^ n) ∧
          f ⟨y, hy⟩ = ∑' n : ℕ, c n * (y - a) ^ n)
    (hg_series :
      ∀ y (hy : y ∈ Set.Ioo (a - r) (a + r)),
        Summable (fun n : ℕ => d n * (y - a) ^ n) ∧
          g ⟨y, hy⟩ = ∑' n : ℕ, d n * (y - a) ^ n)
    (hx : x ∈ Set.Ioo (a - r) (a + r)) :
    f ⟨x, hx⟩ * g ⟨x, hx⟩ =
      ∑' n : ℕ, Real.cauchyProductCoeff c d n * (x - a) ^ n := by
  have hfcAbs : Summable (fun n : ℕ => |c n * (x - a) ^ n|) :=
    SubtypePowerSeries.summable_abs_at c
      (fun y hy => (hf_series y hy).1) hx
  have hgcAbs : Summable (fun n : ℕ => |d n * (x - a) ^ n|) :=
    SubtypePowerSeries.summable_abs_at d
      (fun y hy => (hg_series y hy).1) hx
  have hfcNorm : Summable (fun n : ℕ => ‖c n * (x - a) ^ n‖) := by
    simpa [Real.norm_eq_abs] using hfcAbs
  have hgcNorm : Summable (fun n : ℕ => ‖d n * (x - a) ^ n‖) := by
    simpa [Real.norm_eq_abs] using hgcAbs
  have hCauchy :
      (∑' n : ℕ, c n * (x - a) ^ n) * (∑' n : ℕ, d n * (x - a) ^ n) =
        ∑' n : ℕ,
          ∑ k ∈ Finset.range (n + 1),
            (c k * (x - a) ^ k) * (d (n - k) * (x - a) ^ (n - k)) :=
    tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hfcNorm hgcNorm
  calc
    f ⟨x, hx⟩ * g ⟨x, hx⟩ =
        (∑' n : ℕ, c n * (x - a) ^ n) * (∑' n : ℕ, d n * (x - a) ^ n) := by
          rw [(hf_series x hx).2, (hg_series x hx).2]
    _ =
        ∑' n : ℕ,
          ∑ k ∈ Finset.range (n + 1),
            (c k * (x - a) ^ k) * (d (n - k) * (x - a) ^ (n - k)) :=
          hCauchy
    _ = ∑' n : ℕ, Real.cauchyProductCoeff c d n * (x - a) ^ n := by
          refine congrArg tsum ?_
          funext n
          exact Real.cauchyProductCoeff_mul_pow c d (x - a) n

/-- The pointwise product of two real-analytic functions on a real set subtype is real analytic at any common point of analyticity. -/
theorem IsRealAnalyticAt.mul {E : Set ℝ} {f g : E → ℝ} {a : E}
    (hf : IsRealAnalyticAt E f a) (hg : IsRealAnalyticAt E g a) :
    IsRealAnalyticAt E (fun x => f x * g x) a := by
  rcases hf with ⟨ha, r, hr, hI, c, hc, hfc⟩
  rcases hg with ⟨_, s, hs, hJ, d, hd, hgd⟩
  have hsubI : Set.Ioo ((a : ℝ) - min r s) ((a : ℝ) + min r s) ⊆
      Set.Ioo ((a : ℝ) - r) ((a : ℝ) + r) := by
    intro x hx
    have hle := min_le_left r s
    constructor <;> linarith [hx.1, hx.2]
  have hsubJ : Set.Ioo ((a : ℝ) - min r s) ((a : ℝ) + min r s) ⊆
      Set.Ioo ((a : ℝ) - s) ((a : ℝ) + s) := by
    intro x hx
    have hle := min_le_right r s
    constructor <;> linarith [hx.1, hx.2]
  refine ⟨ha, min r s, lt_min hr hs, hsubI.trans hI,
    Real.cauchyProductCoeff c d, ?_, ?_⟩
  · intro x hx
    exact (Real.hasSum_cauchyProduct_mul_pow c d (x - (a : ℝ))
      (hc x (hsubI hx)) (hd x (hsubJ hx))).summable
  · intro x hx
    change f ⟨x, hI (hsubI hx)⟩ * g ⟨x, hI (hsubI hx)⟩ = _
    rw [hfc x (hsubI hx), hgd x (hsubJ hx)]
    exact (Real.hasSum_cauchyProduct_mul_pow c d (x - (a : ℝ))
      (hc x (hsubI hx)) (hd x (hsubJ hx))).tsum_eq.symm

/-- The pointwise product of two real-analytic functions on an open real set subtype is real analytic on that set. -/
theorem IsRealAnalyticOn.mul {E : Set ℝ} {f g : E → ℝ}
    (hf : IsRealAnalyticOn E f) (hg : IsRealAnalyticOn E g) :
    IsRealAnalyticOn E (fun x => f x * g x) :=
  ⟨hf.1, fun a => (hf.2 a).mul (hg.2 a)⟩

/-- For `0 < r`, if `f, g : (a-r, a+r) → ℝ` are analytic and have power-series
expansions around `a` with coefficients `c_n` and `d_n` on `(a-r, a+r)`, then
`fg` is analytic on `(a-r, a+r)`, and for every `x` in that interval,
`f(x)g(x) = ∑' n, e_n (x-a)^n` where `e_n = ∑_{m=0}^n c_m d_{n-m}`. -/
theorem IsRealAnalyticOn.mul_eq_cauchyProduct
    {a r : ℝ} (hr : 0 < r)
    (f g : Set.Ioo (a - r) (a + r) → ℝ)
    (hf_analytic : IsRealAnalyticOn (Set.Ioo (a - r) (a + r)) f)
    (hg_analytic : IsRealAnalyticOn (Set.Ioo (a - r) (a + r)) g)
    (c d : ℕ → ℝ)
    (hf_series :
      ∀ x (hx : x ∈ Set.Ioo (a - r) (a + r)),
        Summable (fun n : ℕ => c n * (x - a) ^ n) ∧
          f ⟨x, hx⟩ = ∑' n : ℕ, c n * (x - a) ^ n)
    (hg_series :
      ∀ x (hx : x ∈ Set.Ioo (a - r) (a + r)),
        Summable (fun n : ℕ => d n * (x - a) ^ n) ∧
          g ⟨x, hx⟩ = ∑' n : ℕ, d n * (x - a) ^ n) :
    IsRealAnalyticOn (Set.Ioo (a - r) (a + r)) (fun x => f x * g x) ∧
      ∀ x (hx : x ∈ Set.Ioo (a - r) (a + r)),
        f ⟨x, hx⟩ * g ⟨x, hx⟩ =
          ∑' n : ℕ, Real.cauchyProductCoeff c d n * (x - a) ^ n := by
  refine ⟨hf_analytic.mul hg_analytic, ?_⟩
  intro x hx
  exact SubtypePowerSeries.pointwise_mul_eq_tsum hr f g c d hf_series hg_series hx
