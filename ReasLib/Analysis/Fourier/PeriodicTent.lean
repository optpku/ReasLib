/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Order.ToIntervalMod
public import Mathlib.NumberTheory.ZetaValues

/-!
# The periodic tent function and its cosine series

`Real.periodicTent` extends the profile `1 - 2 * |t| / π` on `[-π, π)` with
period `2π`. On this interval it equals the cosine series with coefficient
`8 / (π² n²)` at positive odd frequencies and zero at even frequencies.
The identity follows by subtracting a half-period translate of the cosine
series for the quadratic Bernoulli polynomial, which cancels the even modes.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 15.
-/

public section

noncomputable section

namespace Real

/-- The cosine Dirichlet series at exponent `2` is π² times the quadratic
Bernoulli polynomial on `[0, 1]`. -/
theorem hasSum_cos_div_sq {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    HasSum (fun n : ℕ => 1 / (n : ℝ) ^ 2 * Real.cos (2 * Real.pi * n * x))
      (Real.pi ^ 2 * (x ^ 2 - x + 1 / 6)) := by
  -- Proof comment: specialize the zeta-value cosine-series formula at `k = 1`, then simplify the
  -- Bernoulli polynomial `B₂(x) = x² - x + 1 / 6`.
  have hraw :
      HasSum (fun n : ℕ => 1 / (n : ℝ) ^ 2 * Real.cos (2 * Real.pi * n * x))
        (((-1 : ℝ) ^ (1 + 1) * (2 * Real.pi) ^ (2 * 1) / 2 / ((2 * 1).factorial : ℝ)) *
          Polynomial.eval x (Polynomial.map (algebraMap ℚ ℝ) (Polynomial.bernoulli 2))) := by
    simpa using (hasSum_one_div_nat_pow_mul_cos (k := 1) one_ne_zero hx)
  have hBernoulli :
      x ^ 2 - x + 1 / 6 =
        Polynomial.eval x (Polynomial.map (algebraMap ℚ ℝ) (Polynomial.bernoulli 2)) := by
      simpa [bernoulliFun] using (bernoulliFun_two x).symm
  have hsumm :
      Summable (fun n : ℕ => 1 / (n : ℝ) ^ 2 * Real.cos (2 * Real.pi * n * x)) := hraw.summable
  refine hsumm.hasSum_iff.mpr ?_
  calc
    ∑' n : ℕ, 1 / (n : ℝ) ^ 2 * Real.cos (2 * Real.pi * n * x)
        =
          (((-1 : ℝ) ^ (1 + 1) * (2 * Real.pi) ^ (2 * 1) / 2 / ((2 * 1).factorial : ℝ)) *
            Polynomial.eval x (Polynomial.map (algebraMap ℚ ℝ) (Polynomial.bernoulli 2))) :=
          hraw.tsum_eq
    _ = Real.pi ^ 2 * (x ^ 2 - x + 1 / 6) := by
        rw [← hBernoulli]
        ring

/-- The `2π`-periodic tent function, written using reduction to the
fundamental domain `[-π, π)`. -/
@[expose]
def periodicTent (t : ℝ) : ℝ :=
  1 - 2 * |toIcoMod Real.two_pi_pos (-Real.pi) t| / Real.pi

-- Proof sketch: reduce `t + 2π` and `t` to `[-π, π)` using the periodicity of `toIcoMod` with
-- period `2π`, then unfold `periodicTent`.
/-- The tent function is `2π`-periodic. -/
theorem periodicTent_periodic : Function.Periodic periodicTent (2 * Real.pi) :=
  by
  intro t
  -- Proof comment: `toIcoMod` is already `2π`-periodic, so the tent profile inherits that
  -- periodicity immediately.
  rw [periodicTent, periodicTent, toIcoMod_periodic Real.two_pi_pos (-Real.pi) t]

-- Proof sketch: if `t ∈ [-π, π)`, then `toIcoMod Real.two_pi_pos (-π) t = t`; substitute this into
-- the definition of `periodicTent`.
/-- On the fundamental interval `[-π, π)`, the periodic tent function is `t ↦ 1 - 2 |t| / π`. -/
theorem periodicTent_eq_of_mem_Ico {t : ℝ}
    (ht : t ∈ Set.Ico (-Real.pi) Real.pi) :
    periodicTent t = 1 - 2 * |t| / Real.pi := by
  -- Proof comment: on the fundamental interval, `toIcoMod` fixes the point.
  have ht' : t ∈ Set.Ico (-Real.pi) (-Real.pi + 2 * Real.pi) := by
    refine ⟨ht.1, ?_⟩
    linarith [ht.2]
  rw [periodicTent, (toIcoMod_eq_self Real.two_pi_pos).2 ht']

/-- On `[-π, π)`, the odd cosine series equals the affine tent profile.
-/
theorem oddCosineSeries_eq_tent_of_mem_Ico {t : ℝ}
    (ht : t ∈ Set.Ico (-Real.pi) Real.pi) :
    (∑' n : ℕ, if Odd n then 8 / (Real.pi ^ 2 * (n : ℝ) ^ 2) * Real.cos ((n : ℝ) * t) else 0) =
      1 - 2 * |t| / Real.pi := by
  -- Proof comment: subtract the full cosine-square series at `|t| / (2π)` and at the `1 / 2`
  -- translate; the difference kills the even modes and keeps the odd ones.
  let x : ℝ := |t| / (2 * Real.pi)
  let y : ℝ := x + 1 / 2
  have habs : |t| ≤ Real.pi := by
    exact abs_le.mpr ⟨ht.1, le_of_lt ht.2⟩
  have hx_le_half : x ≤ 1 / 2 := by
    have hdiv : |t| / (2 * Real.pi) ≤ Real.pi / (2 * Real.pi) :=
      div_le_div_of_nonneg_right habs (le_of_lt Real.two_pi_pos)
    have hhalf : Real.pi / (2 * Real.pi) = (1 / 2 : ℝ) := by
      field_simp [Real.pi_ne_zero]
    simpa [x, hhalf] using hdiv
  have hx : x ∈ Set.Icc (0 : ℝ) 1 := by
    refine ⟨by positivity, ?_⟩
    linarith
  have hy : y ∈ Set.Icc (0 : ℝ) 1 := by
    refine ⟨by positivity, ?_⟩
    dsimp [y]
    linarith
  have hxsum := hasSum_cos_div_sq (x := x) hx
  have hysum := hasSum_cos_div_sq (x := y) hy
  have hsum :
      HasSum (fun n : ℕ =>
        if Odd n then 8 / (Real.pi ^ 2 * (n : ℝ) ^ 2) * Real.cos ((n : ℝ) * t) else 0)
        (1 - 2 * |t| / Real.pi) := by
    convert (hxsum.sub hysum).mul_left (4 / Real.pi ^ 2) using 1 <;> try rfl
    · funext n
      have hcosAbs : Real.cos ((n : ℝ) * |t|) = Real.cos ((n : ℝ) * t) := by
        calc
          Real.cos ((n : ℝ) * |t|) = Real.cos |(n : ℝ) * t| := by
            rw [abs_mul, abs_of_nonneg (show 0 ≤ (n : ℝ) by positivity)]
          _ = Real.cos ((n : ℝ) * t) := by rw [Real.cos_abs]
      have hcosx : Real.cos (2 * Real.pi * n * x) = Real.cos ((n : ℝ) * t) := by
        calc
          Real.cos (2 * Real.pi * n * x) = Real.cos ((n : ℝ) * |t|) := by
            dsimp [x]
            congr 1
            field_simp [Real.pi_ne_zero] <;> ring
          _ = Real.cos ((n : ℝ) * t) := hcosAbs
      have hcosy : Real.cos (2 * Real.pi * n * y) = (-1 : ℝ) ^ n * Real.cos ((n : ℝ) * t) := by
        calc
          Real.cos (2 * Real.pi * n * y) = Real.cos ((n : ℝ) * |t| + n * Real.pi) := by
            dsimp [y, x]
            congr 1
            field_simp [Real.pi_ne_zero] <;> ring
          _ = (-1 : ℝ) ^ n * Real.cos ((n : ℝ) * |t|) := Real.cos_add_nat_mul_pi _ n
          _ = (-1 : ℝ) ^ n * Real.cos ((n : ℝ) * t) := by rw [hcosAbs]
      by_cases hn : Odd n
      · rw [ite_eq_left hn, hcosx, hcosy, hn.neg_one_pow]
        ring
      · have hEven : Even n := Nat.not_odd_iff_even.mp hn
        rw [ite_eq_right hn, hcosx, hcosy, hEven.neg_one_pow]
        ring
    · dsimp [x, y]
      field_simp [Real.pi_ne_zero]
      ring
  exact hsum.tsum_eq

end Real
