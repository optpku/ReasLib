/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Probability.Distributions.Geometric
public import ReasLib.Probability.GeneratingFunction
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.Positivity

/-!
# Generating functions of geometric laws

For the number of failures before the first success with probability `p`, the
generating function is `p / (1 - (1 - p) * s)` on the domain of convergence of
the geometric series. At `p = 1 / 2`, the generating function is `1 / (2 - s)`
on `[0, 1]` and admits an explicit fractional-linear formula for every positive
iterate. The `n`th iterate at zero is `n / (n + 1)`.

The fractional-linear formula also holds near one, where the iterates are
analytic, fix one, and have derivative one.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 21.
-/

public section

open Filter
open scoped Topology

namespace ProbabilityTheory

/-- The geometric probability mass function for success probability `0 < p ≤ 1`. -/
noncomputable abbrev geometricPMF {p : ℝ} (hp : 0 < p) (hp₁ : p ≤ 1) : PMF ℕ :=
  (geometricMeasure ⟨p, ⟨hp.le, hp₁⟩⟩).toPMF

/-- The critical geometric offspring distribution is the geometric law of the number of failures
before the first success with success probability `1 / 2`. -/
@[expose]
noncomputable abbrev criticalGeometricPMF : PMF ℕ :=
  geometricPMF
    (show 0 < (1 / 2 : ℝ) by norm_num)
    (show (1 / 2 : ℝ) ≤ 1 by norm_num)

/-- For a geometric law with success probability `0 < p ≤ 1`, its real probability generating
function at `s` is `p / (1 - (1 - p) * s)` when the geometric-series ratio satisfies
`|(1 - p) * s| < 1`. -/
theorem probabilityGeneratingFunctionReal_geometricPMF {p : ℝ} (hp : 0 < p) (hp₁ : p ≤ 1)
    (s : ℝ) (hs : |(1 - p) * s| < 1) :
    probabilityGeneratingFunctionReal (geometricPMF hp hp₁) s = p / (1 - (1 - p) * s) := by
  rw [probabilityGeneratingFunctionReal_apply]
  calc
    ∑' n : ℕ, (geometricPMF hp hp₁ n).toReal * s ^ n
        = ∑' n : ℕ, p * ((1 - p) * s) ^ n := by
          refine tsum_congr fun n ↦ ?_
          let q : unitInterval := ⟨p, ⟨hp.le, hp₁⟩⟩
          have hq : q ≠ 0 := unitInterval.coe_ne_zero.mp hp.ne'
          change ((geometricMeasure q).toPMF n).toReal * s ^ n = _
          rw [MeasureTheory.Measure.toPMF_apply, geometricMeasure_singleton hq,
            ENNReal.toReal_ofReal (geometricMeasure_nonneg q n)]
          change (1 - p) ^ n * p * s ^ n = _
          rw [mul_pow]
          ring
    _ = p * ∑' n : ℕ, ((1 - p) * s) ^ n := by rw [tsum_mul_left]
    _ = p / (1 - (1 - p) * s) := by
          rw [(hasSum_geometric_of_abs_lt_one hs).tsum_eq, div_eq_mul_inv]

/-- On `[0, 1]`, the critical geometric offspring pgf is the fractional-linear map
`s ↦ 1 / (2 - s)`, obtained by summing a geometric series with ratio `s / 2`. -/
theorem criticalGeometricPgf_eq {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    probabilityGeneratingFunctionReal criticalGeometricPMF s = 1 / (2 - s) := by
  have hratio : |(1 - (1 / 2 : ℝ)) * s| < 1 := by
    rw [abs_of_nonneg (mul_nonneg (by norm_num) hs.1)]
    linarith [hs.2]
  rw [criticalGeometricPMF,
    probabilityGeneratingFunctionReal_geometricPMF (p := 1 / 2) (by norm_num) (by norm_num) s hratio]
  rw [show 1 - (1 - (1 / 2 : ℝ)) * s = (2 - s) / 2 by ring, div_div_eq_mul_div]
  norm_num

/-- Every natural iterate of the critical geometric offspring pgf maps `[0, 1]` into itself. -/
private lemma criticalGeometricPgf_iterate_mem_unitInterval (n : ℕ) {s : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    ((probabilityGeneratingFunctionReal criticalGeometricPMF)^[n]) s ∈
      Set.Icc (0 : ℝ) 1 := by
  have hmaps : Set.MapsTo (probabilityGeneratingFunctionReal criticalGeometricPMF)
      (Set.Icc (0 : ℝ) 1) (Set.Icc (0 : ℝ) 1) :=
    fun _ hx ↦ probabilityGeneratingFunctionReal_mem_unitInterval criticalGeometricPMF ⟨_, hx⟩
  exact hmaps.iterate n hs

/-- The Möbius denominator `n + 1 - n * s` stays positive for every natural `n` on `[0, 1]`. -/
private lemma criticalGeometricPgf_denominator_pos {n : ℕ} {s : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    0 < (n + 1 : ℝ) - n * s := by
  have hprod : 0 ≤ (n : ℝ) * (1 - s) :=
    mul_nonneg (Nat.cast_nonneg n) (sub_nonneg.mpr hs.2)
  linarith

/-- The `(m + 1)`st iterate of the critical geometric pgf has a fractional-linear formula on
`[0, 1]`. -/
private lemma criticalGeometricPgf_iterate_succ_eq (m : ℕ) (s : ℝ)
    (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    ((probabilityGeneratingFunctionReal criticalGeometricPMF)^[m + 1]) s =
      ((((m + 1 : ℕ) : ℝ) - m * s) / (m + 2 - (m + 1) * s)) := by
  induction m generalizing s with
  | zero =>
      -- Proof comment: the first positive iterate is the pgf itself, so the geometric-series
      -- computation gives the claimed formula directly.
      simpa [Function.iterate_one] using criticalGeometricPgf_eq hs
  | succ m ih =>
      -- Compose the previous iterate with the fractional-linear pgf.
      have hih := ih s hs
      let z : ℝ :=
        ((((m + 1 : ℕ) : ℝ) - m * s) / (m + 2 - (m + 1) * s))
      have hz :
          z ∈ Set.Icc (0 : ℝ) 1 := by
        have hIterate :
            ((probabilityGeneratingFunctionReal criticalGeometricPMF)^[m + 1]) s ∈
              Set.Icc (0 : ℝ) 1 :=
          criticalGeometricPgf_iterate_mem_unitInterval (m + 1) hs
        rw [hih] at hIterate
        simpa [z] using hIterate
      have hdenBase :
          0 < (((m + 1 : ℕ) : ℝ) + 1) - (((m + 1 : ℕ) : ℝ)) * s :=
        criticalGeometricPgf_denominator_pos (n := m + 1) hs
      have hden :
          0 < (m + 2 : ℝ) - (m + 1) * s := by
        norm_num [Nat.cast_add, Nat.cast_one, add_assoc, add_left_comm, add_comm] at hdenBase ⊢
        exact hdenBase
      have hnextDenBase :
          0 < (((m + 2 : ℕ) : ℝ) + 1) - (((m + 2 : ℕ) : ℝ)) * s :=
        criticalGeometricPgf_denominator_pos (n := m + 2) hs
      have hnextDen :
          0 < (m + 3 : ℝ) - (m + 2) * s := by
        norm_num [Nat.cast_add, Nat.cast_one, add_assoc, add_left_comm, add_comm] at hnextDenBase ⊢
        exact hnextDenBase
      -- Proof comment: rewrite one more iterate through the closed pgf formula, substitute the
      -- inductive fractional-linear expression, and simplify the resulting rational identity.
      rw [Nat.add_assoc, Function.iterate_succ_apply']
      rw [hih]
      rw [criticalGeometricPgf_eq hz]
      dsimp [z]
      norm_num [Nat.cast_add, Nat.cast_one, add_assoc, add_left_comm, add_comm]
      field_simp [ne_of_gt hden, ne_of_gt hnextDen]
      ring

/-- For the critical geometric offspring distribution, whose probability generating
function is `probabilityGeneratingFunctionReal criticalGeometricPMF`, equivalently
`ψ(s) = 1 / (2 - s)`, the `n`th iterate satisfies
`ψ^[n] (s) = (n - (n - 1) s) / (n + 1 - n s)` for every positive `n` and every `s ∈ [0,1]`. -/
theorem criticalGeometricPgf_iterate_eq (n : ℕ) (hn : 1 ≤ n) (s : ℝ)
    (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    ((probabilityGeneratingFunctionReal criticalGeometricPMF)^[n]) s =
      (((n : ℝ) - (n - 1) * s) / (n + 1 - n * s)) := by
  have hn_pos : 0 < n := lt_of_lt_of_le Nat.zero_lt_one hn
  rcases Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn_pos) with ⟨m, rfl⟩
  have hmain := criticalGeometricPgf_iterate_succ_eq m s hs
  -- Proof comment: after writing the positive index as `m + 1`, the iterate formula is exactly
  -- the dedicated positive-iterate helper.
  norm_num [Nat.cast_add, Nat.cast_one, add_assoc, add_left_comm, add_comm] at hmain ⊢
  exact hmain

/-- On `|s| < 2`, the critical geometric offspring pgf is the fractional
linear map `s ↦ 1 / (2 - s)`. -/
lemma criticalGeometricPgf_eq_of_abs_lt_two {s : ℝ} (hs : |s| < 2) :
    probabilityGeneratingFunctionReal criticalGeometricPMF s = 1 / (2 - s) := by
  have hratio : |(1 - (1 / 2 : ℝ)) * s| < 1 := by
    rw [show (1 - (1 / 2 : ℝ)) * s = s / 2 by ring, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  rw [criticalGeometricPMF,
    probabilityGeneratingFunctionReal_geometricPMF (p := 1 / 2) (by norm_num) (by norm_num) s hratio]
  rw [show 1 - (1 - (1 / 2 : ℝ)) * s = (2 - s) / 2 by ring, div_div_eq_mul_div]
  norm_num

/-- If `s` stays within `1 / (n + 1)` of `1`, then the Möbius
denominator `n + 1 - n * s` is positive. -/
lemma criticalGeometricPgf_denominator_pos_near_one {n : ℕ} {s : ℝ}
    (hs : |s - 1| < 1 / (n + 1 : ℝ)) :
    0 < (n + 1 : ℝ) - n * s := by
  -- Proof comment: write the denominator as `1 - n * (s - 1)` and use the upper half of the
  -- radius bound around `1`.
  cases n with
  | zero =>
      norm_num
  | succ n =>
      have hs_upper := (abs_lt.mp hs).2
      norm_num [Nat.cast_add, Nat.cast_one, add_assoc, add_left_comm, add_comm] at hs_upper ⊢
      have hmul : (n.succ : ℝ) * (s - 1) < 1 := by
        have hs_mul : (n.succ : ℝ) * (s - 1) < (n.succ : ℝ) * (1 / (n + 2 : ℝ)) := by
          simpa [one_div] using mul_lt_mul_of_pos_left hs_upper (by positivity)
        have hfrac : (n.succ : ℝ) * (1 / (n + 2 : ℝ)) < 1 := by
          field_simp [show (n + 2 : ℝ) ≠ 0 by positivity]
          norm_num [Nat.cast_add, Nat.cast_one, add_assoc, add_left_comm, add_comm]
        linarith
      norm_num [Nat.cast_add, Nat.cast_one, add_assoc, add_left_comm, add_comm] at hmul ⊢
      nlinarith

/-- If `s` stays within `1 / (n + 1)` of `1`, then the Möbius numerator
`n - (n - 1) * s` is positive. -/
private lemma criticalGeometricPgf_numerator_pos_near_one {n : ℕ} (hn : 1 ≤ n)
    {s : ℝ}
    (hs : |s - 1| < 1 / (n + 1 : ℝ)) :
    0 < (n : ℝ) - (n - 1 : ℕ) * s := by
  -- Proof comment: rewrite the numerator as `1 - (n - 1) * (s - 1)` and again use the radius
  -- bound around `1`.
  cases n with
  | zero =>
      cases hn
  | succ n =>
      cases n with
      | zero =>
          norm_num
      | succ m =>
          have hs_upper := (abs_lt.mp hs).2
          norm_num [Nat.cast_add, Nat.cast_one, add_assoc, add_left_comm, add_comm] at hs_upper ⊢
          have hmul : ((m + 1 : ℕ) : ℝ) * (s - 1) < 1 := by
            have hs_mul :
                ((m + 1 : ℕ) : ℝ) * (s - 1) < ((m + 1 : ℕ) : ℝ) * (1 / (m + 3 : ℝ)) := by
              simpa [one_div] using mul_lt_mul_of_pos_left hs_upper (by positivity)
            have hfrac : (((m + 1 : ℕ) : ℝ) * (1 / (m + 3 : ℝ))) < 1 := by
              field_simp [show (m + 3 : ℝ) ≠ 0 by positivity]
              norm_num [Nat.cast_add, Nat.cast_one, add_assoc, add_left_comm, add_comm]
            linarith
          norm_num [Nat.cast_add, Nat.cast_one, add_assoc, add_left_comm, add_comm] at hmul ⊢
          nlinarith

/-- Under the local radius condition around `1`, the fractional-linear
iterate value stays in `(0, 2)`. -/
private lemma criticalGeometricPgf_value_mem_Ioo_near_one {n : ℕ}
    (hn : 1 ≤ n) {s : ℝ} (hs : |s - 1| < 1 / (n + 1 : ℝ)) :
    0 < (((n : ℝ) - (n - 1) * s) / (n + 1 - n * s)) ∧
      (((n : ℝ) - (n - 1) * s) / (n + 1 - n * s)) < 2 := by
  have hnum :
      0 < (n : ℝ) - (n - 1) * s :=
    by
      simpa [Nat.cast_sub hn] using
        criticalGeometricPgf_numerator_pos_near_one hn hs
  have hden : 0 < (n + 1 : ℝ) - n * s :=
    criticalGeometricPgf_denominator_pos_near_one hs
  have hs_upper := (abs_lt.mp hs).2
  have hlt :
      (((n : ℝ) - (n - 1) * s) / (n + 1 - n * s)) < 2 := by
    rw [div_lt_iff₀ hden]
    have hs_mul : (n + 1 : ℝ) * (s - 1) < 1 := by
      have hs_mul' :
          (n + 1 : ℝ) * (s - 1) < (n + 1 : ℝ) * (1 / (n + 1 : ℝ)) := by
        simpa [one_div] using mul_lt_mul_of_pos_left hs_upper (by positivity)
      have h_cancel : (n + 1 : ℝ) * (1 / (n + 1 : ℝ)) = 1 := by
        field_simp
      rw [h_cancel] at hs_mul'
      exact hs_mul'
    nlinarith
  exact ⟨div_pos hnum hden, hlt⟩

/-- The positive iterates satisfy the Möbius formula on a small
neighborhood of the fixed point `1`. -/
private lemma criticalGeometricPgf_iterate_succ_eq_of_abs_sub_one_lt
    (m : ℕ) {s : ℝ} (hs : |s - 1| < 1 / (m + 2 : ℝ)) :
    ((probabilityGeneratingFunctionReal criticalGeometricPMF)^[m + 1]) s =
      ((((m + 1 : ℕ) : ℝ) - m * s) / (m + 2 - (m + 1) * s)) := by
  induction m generalizing s with
  | zero =>
      have hs_lower := (abs_lt.mp hs).1
      have hs_upper := (abs_lt.mp hs).2
      have hs_pos : 0 < s := by
        linarith
      have hs_lt_two : s < 2 := by
        linarith
      have hs_abs_lt_two : |s| < 2 := by
        simpa [abs_of_pos hs_pos] using hs_lt_two
      -- Proof comment: the first positive iterate is just the pgf itself, so the local
      -- geometric-series formula closes the base step.
      simpa [Function.iterate_one] using
        criticalGeometricPgf_eq_of_abs_lt_two hs_abs_lt_two
  | succ m ih =>
      norm_num [Nat.cast_add, Nat.cast_one, add_assoc, add_left_comm, add_comm] at hs
      have hbound :
          (m + 3 : ℝ)⁻¹ < (m + 2 : ℝ)⁻¹ := by
        field_simp
        nlinarith
      have hs' : |s - 1| < (m + 2 : ℝ)⁻¹ := lt_trans hs hbound
      have hih := ih (by simpa [one_div] using hs')
      have hm_pos : 1 ≤ m + 1 := Nat.succ_le_succ (Nat.zero_le m)
      have hs_for_m1 : |s - 1| < (↑m + 1 + 1 : ℝ)⁻¹ := by
        simpa [show (2 : ℝ) = 1 + 1 by norm_num, add_assoc] using hs'
      have hz_pos_lt_two :=
        by
          simpa [Nat.cast_add, Nat.cast_one, add_assoc, add_left_comm, add_comm, one_div,
            show (2 : ℝ) = 1 + 1 by norm_num] using
            criticalGeometricPgf_value_mem_Ioo_near_one (n := m + 1)
              (s := s) hm_pos (by simpa [one_div] using hs_for_m1)
      have hz_abs_lt_two :
          |((((m + 1 : ℕ) : ℝ) - m * s) / (m + 2 - (m + 1) * s))| < 2 := by
        simpa [abs_of_pos hz_pos_lt_two.1, Nat.cast_add, Nat.cast_one, add_assoc, add_left_comm,
          add_comm, show (2 : ℝ) = 1 + 1 by norm_num] using hz_pos_lt_two.2
      have hden :
          0 < (m + 2 : ℝ) - (m + 1) * s :=
        by
          simpa [Nat.cast_add, Nat.cast_one, add_assoc, add_left_comm, add_comm, one_div,
            show (2 : ℝ) = 1 + 1 by norm_num] using
            criticalGeometricPgf_denominator_pos_near_one (n := m + 1)
              (s := s) (by simpa [one_div] using hs_for_m1)
      have hnextDen :
          0 < (m + 3 : ℝ) - (m + 2) * s :=
        by
          have hs_for_m2 : |s - 1| < (↑m + 2 + 1 : ℝ)⁻¹ := by
            simpa [show (3 : ℝ) = 2 + 1 by norm_num, add_assoc] using hs
          simpa [Nat.cast_add, Nat.cast_one, add_assoc, add_left_comm, add_comm, one_div,
            show (3 : ℝ) = 2 + 1 by norm_num] using
            criticalGeometricPgf_denominator_pos_near_one (n := m + 2)
              (s := s) (by simpa [one_div] using hs_for_m2)
      -- Proof comment: rewrite the next iterate through the local pgf formula and simplify the
      -- resulting rational identity once both denominators are known to be nonzero.
      rw [Nat.add_assoc, Function.iterate_succ_apply', hih]
      rw [criticalGeometricPgf_eq_of_abs_lt_two hz_abs_lt_two]
      norm_num [Nat.cast_add, Nat.cast_one, add_assoc, add_left_comm, add_comm]
      field_simp [ne_of_gt hden, ne_of_gt hnextDen]
      ring

/-- Close to `1`, the `n`th iterate of the critical geometric offspring
pgf is the fractional-linear expression. -/
lemma criticalGeometricPgf_iterate_eq_of_abs_sub_one_lt
    {n : ℕ} (hn : 1 ≤ n) {s : ℝ}
    (hs : |s - 1| < 1 / (n + 1 : ℝ)) :
    ((probabilityGeneratingFunctionReal criticalGeometricPMF)^[n]) s =
      (((n : ℝ) - (n - 1) * s) / (n + 1 - n * s)) := by
  rcases Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_one hn)) with
    ⟨m, rfl⟩
  have hs' : |s - 1| < 1 / (m + 2 : ℝ) := by
    simpa [Nat.cast_add, Nat.cast_one, add_assoc, add_left_comm, add_comm,
      show (2 : ℝ) = 1 + 1 by norm_num] using hs
  -- Proof comment: after writing the positive iterate index as `m + 1`, the general wrapper is
  -- exactly the already-proved successor-step formula.
  simpa [Nat.cast_add, Nat.cast_one, add_assoc, add_left_comm, add_comm,
    show (2 : ℝ) = 1 + 1 by norm_num] using
    criticalGeometricPgf_iterate_succ_eq_of_abs_sub_one_lt (m := m)
      (s := s) hs'

/-- Every positive iterate of the critical geometric offspring pgf agrees
near `1` with its explicit fractional-linear model. -/
lemma criticalGeometricPgf_iterate_eq_fractionalLinear_nhds_one
    {n : ℕ} (hn : 1 ≤ n) :
    ((probabilityGeneratingFunctionReal criticalGeometricPMF)^[n]) =ᶠ[𝓝 (1 : ℝ)]
      fun s ↦ (((n : ℝ) - (n - 1) * s) / (n + 1 - n * s)) := by
  rcases Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_one hn)) with
    ⟨m, rfl⟩
  have h_ball :
      ∀ᶠ s : ℝ in 𝓝 (1 : ℝ), |s - 1| < 1 / (m + 2 : ℝ) := by
    have h_radius : 0 < (1 / (m + 2 : ℝ)) := by positivity
    simpa [Metric.ball, Real.dist_eq] using!
      Metric.ball_mem_nhds (1 : ℝ) h_radius
  -- Proof comment: the local Möbius formula is already proved on the explicit radius around `1`,
  -- so the neighborhood statement is just the corresponding filter lift.
  filter_upwards [h_ball] with s hs
  simpa [Nat.cast_add, Nat.cast_one, add_assoc, add_left_comm, add_comm,
    show (2 : ℝ) = 1 + 1 by norm_num] using
    criticalGeometricPgf_iterate_succ_eq_of_abs_sub_one_lt (m := m)
      (s := s) hs

/-- Near `1`, the critical geometric offspring pgf agrees with the
fractional-linear model `s ↦ 1 / (2 - s)`. -/
lemma criticalGeometricPgf_eq_fractionalLinear_nhds_one :
    probabilityGeneratingFunctionReal criticalGeometricPMF =ᶠ[𝓝 (1 : ℝ)]
      fun s ↦ 1 / (2 - s) := by
  -- Proof comment: a radius-`1` neighborhood of `1` stays inside `(-2, 2)`, where the explicit
  -- pgf formula already holds.
  have h_ball : ∀ᶠ s : ℝ in 𝓝 (1 : ℝ), |s - 1| < 1 := by
    simpa [Metric.ball, Real.dist_eq] using! Metric.ball_mem_nhds (1 : ℝ) (by norm_num : (0 : ℝ) < 1)
  filter_upwards [h_ball] with s hs
  have hs_pos : 0 < s := by
    have hs_lower := (abs_lt.mp hs).1
    linarith
  have hs_lt_two : s < 2 := by
    have hs_upper := (abs_lt.mp hs).2
    linarith
  have hs_abs_lt_two : |s| < 2 := by
    simpa [abs_of_pos hs_pos] using hs_lt_two
  exact criticalGeometricPgf_eq_of_abs_lt_two hs_abs_lt_two

/-- The critical geometric offspring pgf fixes `1`. -/
lemma criticalGeometricPgf_eval_one :
    probabilityGeneratingFunctionReal criticalGeometricPMF 1 = 1 := by
  rw [criticalGeometricPgf_eq (s := 1) (by simp)]
  norm_num

/-- The critical geometric offspring pgf is analytic at the fixed point
`1`. -/
lemma criticalGeometricPgf_analyticAt_one :
    AnalyticAt ℝ (probabilityGeneratingFunctionReal criticalGeometricPMF) 1 := by
  -- Proof comment: transfer analyticity from the rational model `s ↦ 1 / (2 - s)` using the
  -- neighborhood equality around `1`.
  have h_frac : AnalyticAt ℝ (fun s : ℝ ↦ 1 / (2 - s)) 1 := by
    have h_sub : AnalyticAt ℝ (fun s : ℝ ↦ 2 - s) 1 := by
      fun_prop
    simpa [one_div] using! h_sub.inv (by norm_num : (2 : ℝ) - 1 ≠ 0)
  exact h_frac.congr criticalGeometricPgf_eq_fractionalLinear_nhds_one.symm

/-- Every iterate of the critical geometric offspring pgf still fixes `1`.
-/
lemma criticalGeometricPgf_iterate_eval_one (n : ℕ) :
    ((probabilityGeneratingFunctionReal criticalGeometricPMF)^[n]) 1 = 1 := by
  induction n with
  | zero =>
      simp
  | succ n ih =>
      -- Proof comment: once the previous iterate lands at the fixed point `1`, the next pgf
      -- application also returns `1`.
      simp [Function.iterate_succ_apply', ih, criticalGeometricPgf_eval_one]

/-- Every iterate of the critical geometric offspring pgf is analytic at
the fixed point `1`. -/
lemma criticalGeometricPgf_iterate_analyticAt_one (n : ℕ) :
    AnalyticAt ℝ (((probabilityGeneratingFunctionReal criticalGeometricPMF)^[n])) 1 := by
  induction n with
  | zero =>
      simpa using (analyticAt_id : AnalyticAt ℝ (fun s : ℝ ↦ s) 1)
  | succ n ih =>
      -- Proof comment: compose the analytic pgf with the previous analytic iterate, using that
      -- the iterate value at `1` is still the fixed point.
      simpa [Function.iterate_succ_apply'] using
        ih.comp_of_eq criticalGeometricPgf_analyticAt_one
          criticalGeometricPgf_eval_one

/-- Every iterate of the critical geometric offspring pgf has derivative
`1` at the fixed point `1`. -/
lemma criticalGeometricPgf_iterate_hasDerivAt_one (n : ℕ) :
    HasDerivAt (((probabilityGeneratingFunctionReal criticalGeometricPMF)^[n])) 1 1 := by
  induction n with
  | zero =>
      simpa using (hasDerivAt_id (1 : ℝ))
  | succ n ih =>
      -- Proof comment: the pgf derivative at `1` is `1`, so composing with the previous iterate
      -- preserves the unit derivative.
      have hpgf :
          HasDerivAt (probabilityGeneratingFunctionReal criticalGeometricPMF) 1 1 := by
        have h_frac :
            HasDerivAt (fun s : ℝ ↦ 1 / (2 - s)) 1 1 := by
          have hsub : HasDerivAt (fun s : ℝ ↦ 2 - s) (-1) 1 := by
            simpa only [id_eq] using HasDerivAt.const_sub (2 : ℝ) (hasDerivAt_id (1 : ℝ))
          have h_inv :
              HasDerivAt (fun s : ℝ ↦ (2 - s)⁻¹)
                (-(-1 : ℝ) / ((2 : ℝ) - 1) ^ 2) 1 := by
            exact hsub.inv (by norm_num : (2 : ℝ) - 1 ≠ 0)
          norm_num at h_inv
          simpa [one_div] using h_inv
        exact h_frac.congr_of_eventuallyEq criticalGeometricPgf_eq_fractionalLinear_nhds_one
      simpa [Function.iterate_succ_apply'] using
        ih.comp_of_eq (x := (1 : ℝ)) hpgf criticalGeometricPgf_eval_one.symm

/-- The `n`th iterate of the critical geometric offspring generating function at zero
is `n / (n + 1)`, including the identity iterate at `n = 0`. -/
theorem criticalGeometricPgf_iterate_zero (n : ℕ) :
    ((probabilityGeneratingFunctionReal criticalGeometricPMF)^[n]) 0 =
      (n : ℝ) / ((n : ℝ) + 1) := by
  cases n with
  | zero => simp
  | succ n =>
      simpa using criticalGeometricPgf_iterate_eq (n + 1) (by omega) 0 (by simp)

end ProbabilityTheory
