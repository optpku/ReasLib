/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen, Wanli Ma, Zhiyan Wang, Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Real.Sqrt
public import ReasLib.Data.Real.Positive
public import Mathlib.Analysis.Normed.Group.Real
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Topology.UniformSpace.HeineCantor
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-!
# Square-root estimates and scalar identities

On the nonnegative reals, the square-root map satisfies
`|√x - √y| ≤ √|x - y|`, giving uniform continuity. It is Lipschitz on
`[1, ∞)` and fails to be Lipschitz on `[0, ∞)` or `[0, 1]`.

The module also gives attained upper bounds for a scalar barrier objective
and its semicircle variant, verifies radical formulas for roots of scalar
equations, and converts square-root rate bounds to iteration bounds.
Product and quotient identities simplify expressions involving square roots
of nonnegative or positive reals.

## References

* Amir Beck, *First-Order Methods in Optimization*, Chapters 4, 6, 8, and 10.
* Jiří Lebl, *Introduction to Real Analysis, Volume I*, Sections 3.4 and 7.5.
* Yurii Nesterov, *Introductory Lectures on Convex Optimization: A Basic Course*, Chapter 6.
* R. Tyrrell Rockafellar, *Convex Analysis*, Section 12.
-/

@[expose] public section

/-- For a nonnegative real number `d` and `α ∈ [0, 1]`, the scalar objective
`α * d + √(1 - α²)` is bounded above by `√(d² + 1)`. -/
public lemma scalarBarrierObjective_le (d α : ℝ) (hd : 0 ≤ d) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    α * d + Real.sqrt (1 - α ^ (2 : ℕ)) ≤ Real.sqrt (d ^ (2 : ℕ) + 1) := by
  have hαsq_le : α ^ (2 : ℕ) ≤ 1 := by
    nlinarith [hα0, hα1]
  have hrad_nonneg : 0 ≤ 1 - α ^ (2 : ℕ) := sub_nonneg.mpr hαsq_le
  have hlhs_nonneg : 0 ≤ α * d + Real.sqrt (1 - α ^ (2 : ℕ)) := by
    positivity
  have hsq : (α * d + Real.sqrt (1 - α ^ (2 : ℕ))) ^ (2 : ℕ) ≤ d ^ (2 : ℕ) + 1 := by
    -- Squaring the objective turns the difference from `d² + 1` into a manifest square.
    have haux : 0 ≤ (d * Real.sqrt (1 - α ^ (2 : ℕ)) - α) ^ (2 : ℕ) := by
      positivity
    have hsqrt_sq : Real.sqrt (1 - α ^ (2 : ℕ)) ^ (2 : ℕ) = 1 - α ^ (2 : ℕ) := by
      rw [Real.sq_sqrt hrad_nonneg]
    nlinarith [haux, hsqrt_sq]
  exact (Real.le_sqrt hlhs_nonneg (by positivity)).2 hsq

/-- The explicit optimizer
`d / √(d² + 1)` attains the scalar upper bound `√(d² + 1)`. -/
public lemma scalarBarrierObjective_eq_optimizer (d : ℝ) :
    (d / Real.sqrt (d ^ (2 : ℕ) + 1)) * d +
        Real.sqrt (1 - (d / Real.sqrt (d ^ (2 : ℕ) + 1)) ^ (2 : ℕ)) =
      Real.sqrt (d ^ (2 : ℕ) + 1) := by
  set t : ℝ := Real.sqrt (d ^ (2 : ℕ) + 1)
  have ht_pos : 0 < t := by
    -- The optimizer denominator is the square root of a strictly positive number.
    dsimp [t]
    apply Real.sqrt_pos.2
    positivity
  have ht_ne : t ≠ 0 := ne_of_gt ht_pos
  have ht_sq : t ^ (2 : ℕ) = d ^ (2 : ℕ) + 1 := by
    -- Squaring `t` removes the square root.
    dsimp [t]
    rw [Real.sq_sqrt]
    positivity
  have hrad : 1 - (d / t) ^ (2 : ℕ) = (1 / t) ^ (2 : ℕ) := by
    -- The optimizer leaves exactly the reciprocal denominator inside the radical.
    field_simp [pow_two, ht_ne]
    rw [ht_sq]
    ring
  have hsqrt : Real.sqrt (1 - (d / t) ^ (2 : ℕ)) = 1 / t := by
    -- The reciprocal is nonnegative, so `sqrt` removes the square.
    rw [hrad]
    have hnonneg : 0 ≤ 1 / t := by
      positivity
    rw [Real.sqrt_sq hnonneg]
  change d / t * d + Real.sqrt (1 - (d / t) ^ (2 : ℕ)) = t
  rw [hsqrt]
  field_simp [ht_ne]
  simpa [pow_two, add_comm] using ht_sq.symm

namespace Real

/-- For a nonnegative radius `a` and `|x| ≤ a`, the semicircle objective
`x * s + √(a² - x²)` is bounded by `a * √(1 + s²)` for every real slope `s`. -/
theorem semicircleObjective_le {a x s : ℝ} (ha : 0 ≤ a) (hx : |x| ≤ a) :
    x * s + Real.sqrt (a ^ 2 - x ^ 2) ≤ a * Real.sqrt (1 + s ^ 2) := by
  rcases ha.eq_or_lt with rfl | ha_pos
  · have hx_zero : x = 0 := abs_eq_zero.mp (le_antisymm hx (abs_nonneg x))
    simp [hx_zero]
  · have hscaled := scalarBarrierObjective_le |s| (|x| / a) (abs_nonneg s)
      (div_nonneg (abs_nonneg x) ha_pos.le) ((div_le_one ha_pos).2 hx)
    have hrad : a ^ 2 - x ^ 2 = a ^ 2 * (1 - (|x| / a) ^ 2) := by
      rw [div_pow, sq_abs]
      field_simp [ha_pos.ne']
    have hprod : a * (|x| / a * |s|) = |x| * |s| := by
      field_simp [ha_pos.ne']
    calc
      x * s + Real.sqrt (a ^ 2 - x ^ 2) ≤ |x| * |s| + Real.sqrt (a ^ 2 - x ^ 2) :=
        add_le_add (by simpa only [abs_mul] using le_abs_self (x * s)) le_rfl
      _ = a * (|x| / a * |s| + Real.sqrt (1 - (|x| / a) ^ 2)) := by
        rw [hrad, Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha_pos.le, mul_add, hprod]
      _ ≤ a * Real.sqrt (1 + s ^ 2) := by
        simpa only [sq_abs, add_comm] using mul_le_mul_of_nonneg_left hscaled ha_pos.le

/-- For a nonnegative radius `a` and any real slope `s`, the point
`a * s / √(1 + s²)` lies in `[-a, a]` and attains `a * √(1 + s²)` in the semicircle objective. -/
theorem exists_semicircleObjective_eq (a s : ℝ) (ha : 0 ≤ a) :
    ∃ x : ℝ, |x| ≤ a ∧ x * s + Real.sqrt (a ^ 2 - x ^ 2) = a * Real.sqrt (1 + s ^ 2) := by
  let t := Real.sqrt (1 + s ^ 2)
  have ht : 0 < t := Real.sqrt_pos.2 (by positivity)
  have hs : |s| ≤ t := Real.abs_le_sqrt (by linarith)
  refine ⟨a * (s / t), ?_, ?_⟩
  · rw [abs_mul, abs_of_nonneg ha, abs_div, abs_of_pos ht]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left ((div_le_one ht).2 hs) ha
  · have hrad : a ^ 2 - (a * (s / t)) ^ 2 = a ^ 2 * (1 - (s / t) ^ 2) := by ring
    have hunit : s / t * s + Real.sqrt (1 - (s / t) ^ 2) = t := by
      simpa only [t, add_comm] using scalarBarrierObjective_eq_optimizer s
    rw [hrad, Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha]
    calc
      a * (s / t) * s + a * Real.sqrt (1 - (s / t) ^ 2) =
          a * (s / t * s + Real.sqrt (1 - (s / t) ^ 2)) := by rw [mul_add, mul_assoc]
      _ = a * t := by rw [hunit]

end Real

/-- For positive λ and x, the radical `(-1 + √(1 + 12 λ x)) / (6 λ)` satisfies `3 λ r² + r - x = 0`. -/
theorem nonnegative_cubic_candidate_root_eq
    (lam x : ℝ) (hlam : 0 < lam) (hx : 0 < x) :
    3 * lam * (((-1 + Real.sqrt (1 + 12 * lam * x)) / (6 * lam)) ^ 2) +
        ((-1 + Real.sqrt (1 + 12 * lam * x)) / (6 * lam)) - x = 0 := by
  -- Solve the displayed quadratic by first isolating the square root and then squaring.
  have hlin :
      6 * lam * (((-1 + Real.sqrt (1 + 12 * lam * x)) / (6 * lam))) + 1 =
        Real.sqrt (1 + 12 * lam * x) := by
    have hden : (6 : ℝ) * lam ≠ 0 := by
      nlinarith
    field_simp [hden]
    ring_nf
  have hsq :
      (6 * lam * (((-1 + Real.sqrt (1 + 12 * lam * x)) / (6 * lam))) + 1) ^ 2 =
        1 + 12 * lam * x := by
    rw [hlin]
    exact Real.sq_sqrt (by nlinarith [hlam, hx])
  nlinarith [hsq]

/-- For positive λ, the quadratic-root expression `(x + √(x² + 4 λ)) / 2` is strictly positive. -/
theorem scalar_log_barrier_candidate_pos
    (lam x : ℝ) (hlam : 0 < lam) :
    0 < (x + Real.sqrt (x ^ 2 + 4 * lam)) / 2 := by
  -- The square-root term strictly dominates `-x`, so the numerator is positive.
  have hsqrt : -x < Real.sqrt (x ^ 2 + 4 * lam) := by
    apply Real.lt_sqrt_of_sq_lt
    nlinarith [hlam]
  have hnum : 0 < x + Real.sqrt (x ^ 2 + 4 * lam) := by
    nlinarith
  exact div_pos hnum (by norm_num)

/-- For positive λ, the radical `(x + √(x² + 4 λ)) / 2` satisfies `r² - x r - λ = 0`. -/
theorem scalar_log_barrier_candidate_root_eq
    (lam x : ℝ) (hlam : 0 < lam) :
    ((x + Real.sqrt (x ^ 2 + 4 * lam)) / 2) ^ 2 -
        x * ((x + Real.sqrt (x ^ 2 + 4 * lam)) / 2) - lam = 0 := by
  -- Squaring the defining quadratic-root expression gives the claimed identity.
  have hsq : (Real.sqrt (x ^ 2 + 4 * lam)) ^ 2 = x ^ 2 + 4 * lam := by
    apply Real.sq_sqrt
    nlinarith [hlam]
  field_simp
  nlinarith [hsq]

/-- For nonnegative `M` and positive `ε`, the bound `M / √(k + 1) ≤ ε` implies
`M² / ε² - 1 ≤ k`. -/
lemma iteration_count_lb_of_rate_bound
    (M ε : ℝ) (k : ℕ) (hM : 0 ≤ M) (hε : 0 < ε)
    (h_bound : M / Real.sqrt ((k : ℝ) + 1) ≤ ε) :
    M ^ (2 : ℕ) / ε ^ (2 : ℕ) - 1 ≤ (k : ℝ) := by
  -- The square root denominator is positive because `k + 1 > 0`.
  have hsqrt_pos : 0 < Real.sqrt ((k : ℝ) + 1) := by
    apply Real.sqrt_pos.2
    positivity
  have hsqrt_nonneg : 0 ≤ Real.sqrt ((k : ℝ) + 1) := le_of_lt hsqrt_pos
  -- Multiplying by the positive square root isolates the numerator `M`.
  have h_mul : M ≤ ε * Real.sqrt ((k : ℝ) + 1) := by
    rw [div_le_iff₀ hsqrt_pos] at h_bound
    simpa [mul_comm] using h_bound
  have h_right_nonneg : 0 ≤ ε * Real.sqrt ((k : ℝ) + 1) := by
    exact mul_nonneg (le_of_lt hε) hsqrt_nonneg
  -- Squaring preserves the inequality because both sides are nonnegative.
  have h_sq : M ^ (2 : ℕ) ≤ (ε * Real.sqrt ((k : ℝ) + 1)) ^ (2 : ℕ) := by
    nlinarith [h_mul, hM, h_right_nonneg]
  have hsqrt_sq : Real.sqrt ((k : ℝ) + 1) ^ (2 : ℕ) = (k : ℝ) + 1 := by
    simpa [pow_two] using (Real.sq_sqrt (show 0 ≤ (k : ℝ) + 1 by positivity))
  have h_num : M ^ (2 : ℕ) ≤ ((k : ℝ) + 1) * ε ^ (2 : ℕ) := by
    nlinarith [h_sq, hsqrt_sq]
  have h_div : M ^ (2 : ℕ) / ε ^ (2 : ℕ) ≤ (k : ℝ) + 1 := by
    rw [div_le_iff₀ (by positivity : 0 < ε ^ (2 : ℕ))]
    simpa [mul_comm, mul_left_comm, mul_assoc] using h_num
  nlinarith

/-- For nonnegative `M` and positive `ε`, the bound `M² / ε² - 1 ≤ k` implies
`M / √(k + 1) ≤ ε`. -/
lemma rate_bound_of_iteration_count_lb
    (M ε : ℝ) (k : ℕ) (hM : 0 ≤ M) (hε : 0 < ε)
    (hk : M ^ (2 : ℕ) / ε ^ (2 : ℕ) - 1 ≤ (k : ℝ)) :
    M / Real.sqrt ((k : ℝ) + 1) ≤ ε := by
  -- Rearranging the iteration threshold gives a bound on `M²`.
  have h_div : M ^ (2 : ℕ) / ε ^ (2 : ℕ) ≤ (k : ℝ) + 1 := by
    nlinarith
  have h_num : M ^ (2 : ℕ) ≤ ((k : ℝ) + 1) * ε ^ (2 : ℕ) := by
    rw [div_le_iff₀ (by positivity : 0 < ε ^ (2 : ℕ))] at h_div
    simpa [mul_comm, mul_left_comm, mul_assoc] using h_div
  have hsqrt_pos : 0 < Real.sqrt ((k : ℝ) + 1) := by
    apply Real.sqrt_pos.2
    positivity
  have hsqrt_nonneg : 0 ≤ Real.sqrt ((k : ℝ) + 1) := le_of_lt hsqrt_pos
  have h_right_nonneg : 0 ≤ ε * Real.sqrt ((k : ℝ) + 1) := by
    exact mul_nonneg (le_of_lt hε) hsqrt_nonneg
  have hsqrt_sq : Real.sqrt ((k : ℝ) + 1) ^ (2 : ℕ) = (k : ℝ) + 1 := by
    simpa [pow_two] using (Real.sq_sqrt (show 0 ≤ (k : ℝ) + 1 by positivity))
  -- Matching square bounds and nonnegativity recover the unsquared rate estimate.
  have h_sq : M ^ (2 : ℕ) ≤ (ε * Real.sqrt ((k : ℝ) + 1)) ^ (2 : ℕ) := by
    nlinarith [h_num, hsqrt_sq]
  have h_mul : M ≤ ε * Real.sqrt ((k : ℝ) + 1) := by
    nlinarith [h_sq, hM, h_right_nonneg]
  rw [div_le_iff₀ hsqrt_pos]
  simpa [mul_comm] using h_mul

namespace Real

/-- For `ε, cμ > 0` and `CF ≥ 0`, suppose the scale satisfies `cμ * ε ≤ μ` and the
Lipschitz bound satisfies `Lμ ≤ CL / μ`. Any natural-number count `N` bounded by
`CF * Real.sqrt (Lμ / ε)` is at most `(CF * Real.sqrt (CL / cμ)) / ε`. -/
theorem natCast_le_inv_scale_of_sqrt_bound
    {ε μ Lμ CL CF cμ : ℝ} (hε : 0 < ε) (hcμ : 0 < cμ) (hCF : 0 ≤ CF)
    (hμ : cμ * ε ≤ μ) (hLμ : Lμ ≤ CL / μ) {N : ℕ}
    (hN : (N : ℝ) ≤ CF * Real.sqrt (Lμ / ε)) :
    (N : ℝ) ≤ (CF * Real.sqrt (CL / cμ)) / ε := by
  by_cases hLμε_nonneg : 0 ≤ Lμ / ε
  · have hμ_pos : 0 < μ := lt_of_lt_of_le (mul_pos hcμ hε) hμ
    have hLμ_nonneg : 0 ≤ Lμ := by
      simpa only [zero_mul] using (le_div_iff₀ hε).1 hLμε_nonneg
    have hLμμ_le : Lμ * μ ≤ CL := (le_div_iff₀ hμ_pos).1 hLμ
    have hCL : 0 ≤ CL := (mul_nonneg hLμ_nonneg hμ_pos.le).trans hLμμ_le
    have hLμ_le : Lμ ≤ CL / (cμ * ε) := by
      refine (le_div_iff₀ (mul_pos hcμ hε)).2 ?_
      exact (mul_le_mul_of_nonneg_left hμ hLμ_nonneg).trans hLμμ_le
    have hratio : Lμ / ε ≤ (CL / cμ) / ε ^ (2 : ℕ) := by
      apply (div_le_iff₀ hε).2
      have hscale : (CL / cμ) / ε ^ (2 : ℕ) * ε = CL / (cμ * ε) := by
        field_simp [ne_of_gt hcμ, ne_of_gt hε]
      rw [hscale]
      exact hLμ_le
    have hCLcμ : 0 ≤ CL / cμ := div_nonneg hCL hcμ.le
    have hsqrt_split : Real.sqrt ((CL / cμ) / ε ^ (2 : ℕ)) = Real.sqrt (CL / cμ) / ε := by
      rw [Real.sqrt_div hCLcμ, Real.sqrt_sq_eq_abs, abs_of_pos hε]
    calc
      (N : ℝ) ≤ CF * Real.sqrt (Lμ / ε) := hN
      _ ≤ CF * Real.sqrt ((CL / cμ) / ε ^ (2 : ℕ)) :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hratio) hCF
      _ = (CF * Real.sqrt (CL / cμ)) / ε := by
        rw [hsqrt_split, mul_div_assoc]
  · have hN_zero : (N : ℝ) ≤ 0 := by
      simpa [Real.sqrt_eq_zero_of_nonpos (le_of_not_ge hLμε_nonneg)] using hN
    have hrhs_nonneg : 0 ≤ (CF * Real.sqrt (CL / cμ)) / ε := by
      exact div_nonneg (mul_nonneg hCF (Real.sqrt_nonneg _)) hε.le
    exact le_trans hN_zero hrhs_nonneg


/-- For nonnegative `a` and any real `b`, multiplying `√(a / b)` by `b` gives
`√(a * b)`, with no sign restriction on the scale `b`. -/
lemma sqrt_div_mul_eq_sqrt_mul {a b : ℝ} (ha : 0 ≤ a) :
    Real.sqrt (a / b) * b = Real.sqrt (a * b) := by
  -- Rewrite the quotient square root as a quotient of square roots.
  calc
    Real.sqrt (a / b) * b = (Real.sqrt a / Real.sqrt b) * b := by
      rw [Real.sqrt_div ha b]
    _ = Real.sqrt a * (b / Real.sqrt b) := by
      ring
    _ = Real.sqrt a * Real.sqrt b := by
      rw [Real.div_sqrt]
    _ = Real.sqrt (a * b) := by
      rw [← Real.sqrt_mul ha b]

/-- For nonnegative `x ≤ y`, the increment of the square root is at most the square root of the increment. -/
lemma sqrt_sub_le_sqrt_sub {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    Real.sqrt y - Real.sqrt x ≤ Real.sqrt (y - x) := by
  have hy : 0 ≤ y := le_trans hx hxy
  have hyx_nonneg : 0 ≤ y - x := sub_nonneg.mpr hxy
  have hx_le : Real.sqrt x ≤ Real.sqrt y := Real.sqrt_le_sqrt hxy
  have hmul : x ≤ Real.sqrt y * Real.sqrt x := by
    have hx_nonneg : 0 ≤ Real.sqrt x := Real.sqrt_nonneg _
    have hmul' := mul_le_mul_of_nonneg_right hx_le hx_nonneg
    have hx_sq : Real.sqrt x * Real.sqrt x = x := by
      simpa using Real.mul_self_sqrt hx
    simpa [hx_sq] using hmul'
  have hx_sub_nonpos : x - Real.sqrt y * Real.sqrt x ≤ 0 :=
    sub_nonpos.mpr hmul
  have hsq :
      (Real.sqrt y - Real.sqrt x) ^ 2 =
        (y - x) + 2 * (x - Real.sqrt y * Real.sqrt x) := by
    have hpow :
        (Real.sqrt y - Real.sqrt x) ^ 2 =
          Real.sqrt y ^ 2 - 2 * Real.sqrt y * Real.sqrt x + Real.sqrt x ^ 2 := by
      ring
    have hsqy : Real.sqrt y ^ 2 = y := by
      simpa [pow_two] using Real.mul_self_sqrt hy
    have hsqx : Real.sqrt x ^ 2 = x := by
      simpa [pow_two] using Real.mul_self_sqrt hx
    have hpow' :
        (Real.sqrt y - Real.sqrt x) ^ 2 =
          y - 2 * Real.sqrt y * Real.sqrt x + x := by
      simpa [hsqy, hsqx] using hpow
    have hcalc :
        y - 2 * Real.sqrt y * Real.sqrt x + x =
          (y - x) + 2 * (x - Real.sqrt y * Real.sqrt x) := by ring
    simpa [hcalc] using hpow'
  have hsq_le :
      (Real.sqrt y - Real.sqrt x) ^ 2 ≤ (Real.sqrt (y - x)) ^ 2 := by
    have htwo_nonneg : 0 ≤ (2 : ℝ) := by norm_num
    have htwo_mul :
        2 * (x - Real.sqrt y * Real.sqrt x) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos htwo_nonneg hx_sub_nonpos
    have hsum_le :
        (y - x) + 2 * (x - Real.sqrt y * Real.sqrt x) ≤ y - x := by
      have := add_le_add_left htwo_mul (y - x)
      simpa using this
    have hsq' :
        (Real.sqrt y - Real.sqrt x) ^ 2 ≤ y - x := by
      simpa [hsq] using hsum_le
    have hsqrt_sq :
        (Real.sqrt (y - x)) ^ 2 = y - x := by
      simpa [pow_two] using Real.mul_self_sqrt hyx_nonneg
    simpa [hsqrt_sq] using hsq'
  have hnonneg_sq :
      0 ≤ Real.sqrt y - Real.sqrt x :=
    sub_nonneg.mpr hx_le
  have hnonneg :
      0 ≤ Real.sqrt (y - x) :=
    Real.sqrt_nonneg _
  have habs :
      |Real.sqrt y - Real.sqrt x| ≤ |Real.sqrt (y - x)| :=
    (sq_le_sq).1 hsq_le
  have hleft :
      |Real.sqrt y - Real.sqrt x| = Real.sqrt y - Real.sqrt x :=
    abs_of_nonneg hnonneg_sq
  have hright :
      |Real.sqrt (y - x)| = Real.sqrt (y - x) :=
    abs_of_nonneg hnonneg
  simpa [hleft, hright] using habs

/-- For nonnegative real numbers, the absolute difference of their square roots is bounded by the square root of their absolute difference. -/
lemma abs_sqrt_sub_le_sqrt_abs {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |Real.sqrt x - Real.sqrt y| ≤ Real.sqrt |x - y| := by
  classical
  cases le_total x y with
  | inl hxy =>
      have hle : Real.sqrt x ≤ Real.sqrt y := Real.sqrt_le_sqrt hxy
      have hxabs :
          |Real.sqrt x - Real.sqrt y| = Real.sqrt y - Real.sqrt x := by
        have hnonpos : Real.sqrt x - Real.sqrt y ≤ 0 := sub_nonpos.mpr hle
        simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc]
          using (abs_of_nonpos hnonpos)
      have habs_xy :
          |x - y| = y - x := by
        have hnonpos : x - y ≤ 0 := sub_nonpos.mpr hxy
        simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc]
          using (abs_of_nonpos hnonpos)
      have hle := sqrt_sub_le_sqrt_sub hx hxy
      simpa [hxabs, habs_xy] using hle
  | inr hyx =>
      have hle : Real.sqrt y ≤ Real.sqrt x := Real.sqrt_le_sqrt hyx
      have hxabs :
          |Real.sqrt x - Real.sqrt y| = Real.sqrt x - Real.sqrt y := by
        have hnonneg : 0 ≤ Real.sqrt x - Real.sqrt y := sub_nonneg.mpr hle
        simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc]
          using (abs_of_nonneg hnonneg)
      have habs_xy :
          |x - y| = x - y := by
        have hnonneg : 0 ≤ x - y := sub_nonneg.mpr hyx
        simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc]
          using (abs_of_nonneg hnonneg)
      have hle := sqrt_sub_le_sqrt_sub hy hyx
      simpa [hxabs, habs_xy] using hle

/-- The square root on the subtype `[1, ∞)` is Lipschitz with constant `1 / 2`. -/
lemma lipschitzWith_sqrt_Ici_one :
    LipschitzWith (1 / 2 : NNReal) (fun x : Set.Ici (1 : ℝ) => Real.sqrt x) := by
  classical
  apply LipschitzWith.of_dist_le_mul
  intro x y
  set sx : ℝ := Real.sqrt (x : ℝ)
  set sy : ℝ := Real.sqrt (y : ℝ)
  have hx1 : (1 : ℝ) ≤ (x : ℝ) := x.property
  have hy1 : (1 : ℝ) ≤ (y : ℝ) := y.property
  have hx_nonneg : 0 ≤ (x : ℝ) := le_trans (by norm_num) hx1
  have hy_nonneg : 0 ≤ (y : ℝ) := le_trans (by norm_num) hy1
  have hx_pos : 0 < (x : ℝ) := lt_of_lt_of_le (by norm_num) hx1
  have hy_pos : 0 < (y : ℝ) := lt_of_lt_of_le (by norm_num) hy1
  have hxcalc :
      (sx - sy) * (sx + sy) = (x : ℝ) - (y : ℝ) := by
    have hsq :
        (Real.sqrt (x : ℝ)) ^ 2 = (x : ℝ) := by
      simpa [pow_two, sx] using Real.mul_self_sqrt hx_nonneg
    have hsq' :
        (Real.sqrt (y : ℝ)) ^ 2 = (y : ℝ) := by
      simpa [pow_two, sy] using Real.mul_self_sqrt hy_nonneg
    have h :=
        (sq_sub_sq (Real.sqrt (x : ℝ)) (Real.sqrt (y : ℝ))).symm
    simpa [sx, sy, hsq, hsq', mul_comm, mul_left_comm, mul_assoc] using h
  have hsum_nonneg :
      0 ≤ sx + sy :=
    add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hprod :
      |sx - sy| * (sx + sy) = |(x : ℝ) - (y : ℝ)| := by
    have hleft :
        |sx - sy| * (sx + sy) = |(sx - sy) * (sx + sy)| := by
      calc
        |sx - sy| * (sx + sy)
            = |sx - sy| * |sx + sy| := by simp [abs_of_nonneg hsum_nonneg]
        _ = |(sx - sy) * (sx + sy)| := by
          exact (abs_mul (sx - sy) (sx + sy)).symm
    have hright :
        |(sx - sy) * (sx + sy)| = |(x : ℝ) - (y : ℝ)| := by
      exact congrArg abs hxcalc
    exact hleft.trans hright
  have hsum_pos : 0 < sx + sy :=
    add_pos (Real.sqrt_pos.mpr hx_pos) (Real.sqrt_pos.mpr hy_pos)
  have hratio :
      |sx - sy| = |(x : ℝ) - (y : ℝ)| / (sx + sy) := by
    have hsum_ne : sx + sy ≠ 0 := ne_of_gt hsum_pos
    exact (eq_div_iff_mul_eq hsum_ne).2 hprod
  have hxge_one :
      (1 : ℝ) ≤ sx := by
    have := Real.sqrt_le_sqrt hx1
    simpa [sx] using this
  have hyge_one :
      (1 : ℝ) ≤ sy := by
    have := Real.sqrt_le_sqrt hy1
    simpa [sy] using this
  have hsum_ge_two :
      (2 : ℝ) ≤ sx + sy := by
    have h := add_le_add hxge_one hyge_one
    simpa [sx, sy, one_add_one_eq_two, add_comm, add_left_comm, add_assoc] using h
  have hrec_le :
      1 / (sx + sy) ≤ 1 / 2 :=
    one_div_le_one_div_of_le (by norm_num) hsum_ge_two
  have hratio' :
      |sx - sy| ≤ (1 / 2) * |(x : ℝ) - (y : ℝ)| := by
    have hxratio' :
        |sx - sy|
          = |(x : ℝ) - (y : ℝ)| * (1 / (sx + sy)) := by
      simpa [div_eq_mul_inv] using hratio
    have h :=
        mul_le_mul_of_nonneg_left hrec_le
          (abs_nonneg ((x : ℝ) - (y : ℝ)))
    simpa [hxratio', mul_comm, mul_left_comm, mul_assoc] using h
  simpa [sx, sy, Real.dist_eq] using! hratio'

/-- There is no Lipschitz constant for the square root on the subtype `[0, ∞)`. -/
lemma not_exists_lipschitzWith_sqrt_Ici_zero :
    ¬ ∃ K : NNReal, LipschitzWith K (fun x : Set.Ici (0 : ℝ) => Real.sqrt x) := by
  classical
  intro h
  rcases h with ⟨C, hC⟩
  let K : ℝ := C
  have hK0 : 0 ≤ K := C.property
  have hK : ∀ x y : Set.Ici (0 : ℝ),
      |Real.sqrt x - Real.sqrt y| ≤ K * |(x : ℝ) - (y : ℝ)| := by
    intro x y
    simpa [Real.dist_eq, K] using! hC.dist_le_mul x y
  by_cases hKzero : K = 0
  · have hx := hK ⟨1, by simp⟩ ⟨0, by simp⟩
    have hleft :
        |Real.sqrt (1 : ℝ) - Real.sqrt (0 : ℝ)| = 1 := by simp
    have hright : |(1 : ℝ) - (0 : ℝ)| = 1 := by simp
    have : (1 : ℝ) ≤ 0 := by
      simpa [hleft, hright, hKzero] using hx
    exact (show ¬ ((1 : ℝ) ≤ 0) by norm_num) this
  · have hKpos : 0 < K := lt_of_le_of_ne hK0 (by simpa [eq_comm] using hKzero)
    set t : ℝ := 1 / (2 * K)
    have ht_pos : 0 < t :=
      one_div_pos.mpr (mul_pos (by norm_num) hKpos)
    have ht_ne : t ≠ 0 := ne_of_gt ht_pos
    let x0 : Set.Ici (0 : ℝ) := ⟨t ^ 2, by simpa using sq_nonneg t⟩
    let y0 : Set.Ici (0 : ℝ) := ⟨0, by simp⟩
    have hsqrt_x :
        Real.sqrt (x0 : ℝ) = t := by
      have ht_nonneg : 0 ≤ t := le_of_lt ht_pos
      simpa [x0, t, pow_two, abs_of_pos ht_pos] using Real.sqrt_sq ht_nonneg
    have hsqrt_y :
        Real.sqrt (y0 : ℝ) = 0 := by
      simp [y0]
    have hineq :
        t ≤ K * t ^ 2 := by
      simpa [x0, y0, hsqrt_x, hsqrt_y, abs_of_pos ht_pos,
        abs_of_nonneg (sq_nonneg t)] using hK x0 y0
    have hcontr :
        1 ≤ K * t := by
      have hinv_nonneg : 0 ≤ 1 / t := le_of_lt (one_div_pos.mpr ht_pos)
      have hmult :=
        mul_le_mul_of_nonneg_left hineq hinv_nonneg
      simpa [pow_two, mul_comm, mul_left_comm, mul_assoc, ht_ne] using hmult
    have hcalc : K * t * 2 = 1 := by
      have hKne : K ≠ 0 := hKzero
      have hden : 2 * K ≠ 0 := mul_ne_zero (by norm_num) hKne
      simpa [t, mul_comm, mul_left_comm, mul_assoc, hden] using
        (mul_inv_cancel₀ hden)
    have hKt : K * t = 1 / 2 := by
      have htwo : (2 : ℝ) ≠ 0 := by norm_num
      have hcalc' : (K * t) * 2 = (1 / 2) * 2 := by
        simpa [mul_comm, mul_left_comm, mul_assoc] using hcalc
      exact (mul_right_cancel₀ htwo hcalc')
    have : (1 : ℝ) ≤ 1 / 2 := by simpa [hKt] using hcontr
    exact (show ¬ ((1 : ℝ) ≤ (1 / 2 : ℝ)) by norm_num) this

/-- The square root is uniformly continuous on the subtype of nonnegative real numbers. -/
lemma uniformContinuous_sqrt_Ici_zero :
    UniformContinuous (fun x : Set.Ici (0 : ℝ) => Real.sqrt x) := by
  classical
  refine (Metric.uniformContinuous_iff).2 ?_
  intro ε hε
  have hε2 : 0 < ε / 2 := half_pos hε
  have hδpos : 0 < (ε / 2) ^ 2 := by
    simpa [pow_two] using mul_pos hε2 hε2
  refine ⟨(ε / 2) ^ 2, hδpos, ?_⟩
  intro x y hxy
  have hxy' :
      |(x : ℝ) - (y : ℝ)| < (ε / 2) ^ 2 := by
    have : dist (x : ℝ) (y : ℝ) < (ε / 2) ^ 2 := by
      simpa [Real.dist_eq] using! hxy
    simpa [Real.dist_eq] using! this
  have hx0 : 0 ≤ (x : ℝ) := x.property
  have hy0 : 0 ≤ (y : ℝ) := y.property
  have hineq :=
    abs_sqrt_sub_le_sqrt_abs (x := (x : ℝ)) (y := (y : ℝ)) hx0 hy0
  have hsqrt_le :
      Real.sqrt |(x : ℝ) - (y : ℝ)| ≤ Real.sqrt ((ε / 2) ^ 2) :=
    Real.sqrt_le_sqrt (le_of_lt hxy')
  have hroot_eq :
      Real.sqrt ((ε / 2) ^ 2) = ε / 2 := by
    have hnonneg : 0 ≤ ε / 2 := le_of_lt hε2
    simpa [pow_two, abs_of_nonneg hnonneg] using (Real.sqrt_sq hnonneg)
  have hfinal :
      |Real.sqrt (x : ℝ) - Real.sqrt (y : ℝ)| ≤ ε / 2 :=
    by
      have := le_trans hineq hsqrt_le
      simpa [hroot_eq] using this
  have hstrict :
      |Real.sqrt (x : ℝ) - Real.sqrt (y : ℝ)| < ε :=
    lt_of_le_of_lt hfinal (half_lt_self hε)
  have hdist :
      dist
          (Real.sqrt (x : ℝ))
          (Real.sqrt (y : ℝ)) =
        |Real.sqrt (x : ℝ) - Real.sqrt (y : ℝ)| := by
    simp [Real.dist_eq]
  simpa [hdist] using! hstrict

/-- The square root is uniformly continuous on the closed interval `[0, 1]`. -/
theorem uniformContinuous_sqrt_Icc :
    UniformContinuous (fun x : Set.Icc (0 : ℝ) 1 => Real.sqrt x) := by
  exact CompactSpace.uniformContinuous_of_continuous
    (Real.continuous_sqrt.comp continuous_subtype_val)

/-- There is no Lipschitz constant for the square root on the closed interval `[0, 1]`. -/
theorem not_lipschitzWith_sqrt_Icc :
    ¬ ∃ K : NNReal, LipschitzWith K (fun x : Set.Icc (0 : ℝ) 1 => Real.sqrt x) := by
  classical
  intro h
  rcases h with ⟨K, hK⟩
  have hKge1 : (1 : ℝ) ≤ (K : ℝ) := by
    have h := hK.dist_le_mul (x := ⟨1, by norm_num⟩) (y := ⟨0, by norm_num⟩)
    change dist (Real.sqrt (1 : ℝ)) (Real.sqrt 0) ≤ (K : ℝ) * dist (1 : ℝ) 0 at h
    have hsqrt : dist (Real.sqrt (1 : ℝ)) (Real.sqrt 0) = (1 : ℝ) := by norm_num
    have hdist : dist (1 : ℝ) 0 = (1 : ℝ) := by norm_num
    have : (1 : ℝ) ≤ (K : ℝ) * (1 : ℝ) := by simpa [hsqrt, hdist] using h
    simpa using this
  have hKpos : 0 < (K : ℝ) := lt_of_lt_of_le (by norm_num) hKge1
  set t : ℝ := 1 / (2 * (K : ℝ))
  have ht_pos : 0 < t := by
    have hden_pos : 0 < 2 * (K : ℝ) := mul_pos (by norm_num) hKpos
    exact one_div_pos.mpr hden_pos
  have ht_nonneg : 0 ≤ t := le_of_lt ht_pos
  have ht_le_half : t ≤ 1 / 2 := by
    have hden_le : (2 : ℝ) ≤ 2 * (K : ℝ) := by nlinarith
    have htwo_pos : 0 < (2 : ℝ) := by norm_num
    have h := one_div_le_one_div_of_le htwo_pos hden_le
    simpa [t, mul_comm, mul_left_comm, mul_assoc] using h
  have htsq_le_one : t ^ 2 ≤ 1 := by
    have htsq_le_half : t ^ 2 ≤ (1 / 2) ^ 2 := by nlinarith [ht_nonneg, ht_le_half]
    have hhalf_sq_le_one : (1 / 2 : ℝ) ^ 2 ≤ 1 := by norm_num
    exact htsq_le_half.trans hhalf_sq_le_one
  set x0 : Set.Icc (0 : ℝ) 1 := ⟨t ^ 2, by exact ⟨sq_nonneg t, htsq_le_one⟩⟩
  set y0 : Set.Icc (0 : ℝ) 1 := ⟨0, by simp⟩
  have hineq := hK.dist_le_mul x0 y0
  change dist (Real.sqrt (x0 : ℝ)) (Real.sqrt (y0 : ℝ))
      ≤ (K : ℝ) * dist (x0 : ℝ) (y0 : ℝ) at hineq
  simp [x0, y0] at hineq
  have hineq' : t ≤ (K : ℝ) * t ^ 2 := by
    simpa [Real.sqrt_sq_eq_abs, abs_of_nonneg ht_nonneg] using hineq
  have hcontr : (1 : ℝ) ≤ (K : ℝ) * t := by
    have hfactor_nonneg : 0 ≤ 1 / t := le_of_lt (one_div_pos.mpr ht_pos)
    have h := mul_le_mul_of_nonneg_left hineq' hfactor_nonneg
    have ht_ne : t ≠ 0 := ne_of_gt ht_pos
    simpa [pow_two, ht_ne, mul_comm, mul_left_comm, mul_assoc] using h
  have hKne : (K : ℝ) ≠ 0 := ne_of_gt hKpos
  have hcalc : (K : ℝ) * t = (1 : ℝ) / 2 := by
    unfold t
    field_simp [hKne]
  have : (1 : ℝ) ≤ (1 / 2 : ℝ) := by simpa [hcalc] using hcontr
  linarith

end Real

/-- For positive reals `α` and `β`, the product `√(α / β) * √(αβ)` equals `α`. -/
theorem PosReal.sqrt_div_mul_sqrt_mul (α β : PosReal) :
    Real.sqrt ((α : ℝ) / (β : ℝ)) * Real.sqrt ((α : ℝ) * (β : ℝ)) = (α : ℝ) := by
  have hα : 0 ≤ (α : ℝ) := (PosReal.coe_pos α).le
  have hβ := PosReal.coe_pos β
  rw [← Real.sqrt_div_mul_eq_sqrt_mul (b := (β : ℝ)) hα, ← mul_assoc,
    Real.mul_self_sqrt (div_nonneg hα hβ.le)]
  exact div_mul_cancel₀ _ hβ.ne'
