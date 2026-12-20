/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Proximal.Basic
public import ReasLib.Optimization.Proximal.Defs
public import ReasLib.Analysis.Convex.ExtendedIndicator
public import ReasLib.Analysis.Convex.ProperFunction
public import ReasLib.Analysis.Real.Sqrt
public import Mathlib.Analysis.Normed.Group.Real

/-!
# Proximal mapping of the nonnegative cubic penalty

The penalty equals `lam * u ^ 3` on the nonnegative ray and is infinite
outside it. For `lam > 0`, its unique proximal point is zero at nonpositive
inputs. At a positive input `x`, it is the positive root of
`3 * lam * u ^ 2 + u - x = 0`. Factoring the objective gap at this root
proves optimality and uniqueness.

## References

* Amir Beck, *First-Order Methods in Optimization* (2017), Chapter 6.
-/

@[expose] public section

noncomputable section

/-- The scalar penalty `x ↦ λ x^3` on the nonnegative ray and `∞` on the negative ray. -/
def nonnegative_cubic_penalty (lam : ℝ) : ℝ → EReal :=
  extendedIndicator (Set.Ici (0 : ℝ)) + Real.toEReal ∘ fun x ↦ lam * x ^ 3

/-- Evaluating the nonnegative cubic penalty gives its piecewise finite/`∞` formula. -/
@[simp] theorem nonnegative_cubic_penalty_apply (lam x : ℝ) :
    nonnegative_cubic_penalty lam x =
      if 0 ≤ x then ((lam * x ^ 3 : ℝ) : EReal) else ⊤ := by
  by_cases hx : 0 ≤ x
  · simp [nonnegative_cubic_penalty, extendedIndicator, hx]
  · calc
      nonnegative_cubic_penalty lam x = ⊤ + (((lam * x ^ 3 : ℝ) : EReal)) := by
        have hx' : x ∈ Set.Iio (0 : ℝ) := by simpa using hx
        simp [nonnegative_cubic_penalty, extendedIndicator, hx', EReal.coe_mul, EReal.coe_pow]
      _ = ⊤ := by rw [EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
      _ = if 0 ≤ x then ((lam * x ^ 3 : ℝ) : EReal) else ⊤ := by simp [hx]

/-- The nonnegative cubic penalty is proper: it never equals `-∞` and it is finite at `0`. -/
@[instance] theorem isProper_nonnegative_cubic_penalty (lam : ℝ) :
    IsProperExtendedRealFunction (nonnegative_cubic_penalty lam) := by
  refine ⟨?_, ?_⟩
  · intro x
    by_cases hx : 0 ≤ x
    · rw [nonnegative_cubic_penalty_apply, ite_eq_left hx, EReal.coe_mul, EReal.coe_pow]
      exact EReal.coe_ne_bot _
    · simp [nonnegative_cubic_penalty_apply, hx]
  · refine ⟨0, ?_⟩
    rw [mem_effective_domain]
    simp [nonnegative_cubic_penalty_apply]

/-- At a root of `3 λ r² + r - x = 0`, the cubic proximal objective difference factors as `(u - r)² (λ (u + 2 r) + 1/2)`. -/
theorem nonnegative_cubic_objective_gap
    (lam x r u : ℝ) (hroot : 3 * lam * r ^ 2 + r - x = 0) :
    lam * u ^ 3 + (1 / 2 : ℝ) * (u - x) ^ 2 -
        (lam * r ^ 3 + (1 / 2 : ℝ) * (r - x) ^ 2) =
      (u - r) ^ 2 * (lam * (u + 2 * r) + 1 / 2) := by
  -- Substitute the root equation to expose the square factor `(u - r)^2`.
  have hx : x = 3 * lam * r ^ 2 + r := by
    linarith
  rw [hx]
  ring

/-- For positive λ, the proximal mapping of the cubic penalty on the nonnegative ray is zero when `x ≤ 0` and the positive quadratic root `(-1 + √(1 + 12 λ x)) / (6 λ)` otherwise. -/
theorem prox_nonnegative_cubic_penalty_eq_singleton
    (lam : ℝ) (hlam : 0 < lam) (x : ℝ) :
    prox[nonnegative_cubic_penalty lam] x =
      {if 0 < x then (-1 + Real.sqrt (1 + 12 * lam * x)) / (6 * lam) else 0} := by
  let r : ℝ := if 0 < x then (-1 + Real.sqrt (1 + 12 * lam * x)) / (6 * lam) else 0
  have hr_nonneg : 0 ≤ r := by
    by_cases hx : 0 < x
    · have hsqrt_ge : 1 ≤ Real.sqrt (1 + 12 * lam * x) := by
        apply (Real.one_le_sqrt).2
        nlinarith [hlam, hx]
      have hden : 0 < 6 * lam := by
        nlinarith
      simp [r, hx]
      exact div_nonneg (by nlinarith) hden.le
    · simp [r, hx]
  have hr_value :
      proximal_objective (nonnegative_cubic_penalty lam) x r =
        (((lam * r ^ 3 + (1 / 2 : ℝ) * (r - x) ^ 2 : ℝ)) : EReal) := by
    -- The candidate is feasible, so the indicator contributes `0`.
    simp [proximal_objective_apply, nonnegative_cubic_penalty_apply, hr_nonneg]
  have hr_mem : r ∈ prox[nonnegative_cubic_penalty lam] x := by
    rw [mem_proximal_mapping_iff, isMinOn_univ_iff]
    intro u
    by_cases hu : 0 ≤ u
    · have hu_value :
          proximal_objective (nonnegative_cubic_penalty lam) x u =
            (((lam * u ^ 3 + (1 / 2 : ℝ) * (u - x) ^ 2 : ℝ)) : EReal) := by
        simp [proximal_objective_apply, nonnegative_cubic_penalty_apply, hu]
      by_cases hx : 0 < x
      · have hr_eq :
            r = (-1 + Real.sqrt (1 + 12 * lam * x)) / (6 * lam) := by
          simp [r, hx]
        have hroot : 3 * lam * r ^ 2 + r - x = 0 := by
          simpa [hr_eq] using nonnegative_cubic_candidate_root_eq lam x hlam hx
        -- On the positive branch, the objective gap factors into a square times a nonnegative
        -- coefficient.
        have hgap :
            lam * u ^ 3 + (1 / 2 : ℝ) * (u - x) ^ 2 -
                (lam * r ^ 3 + (1 / 2 : ℝ) * (r - x) ^ 2) =
              (u - r) ^ 2 * (lam * (u + 2 * r) + 1 / 2) := by
          exact nonnegative_cubic_objective_gap lam x r u hroot
        have hcoef : 0 ≤ lam * (u + 2 * r) + 1 / 2 := by
          nlinarith [hlam, hu, hr_nonneg]
        have hsub :
            0 ≤ lam * u ^ 3 + (1 / 2 : ℝ) * (u - x) ^ 2 -
                (lam * r ^ 3 + (1 / 2 : ℝ) * (r - x) ^ 2) := by
          rw [hgap]
          positivity
        have hmain :
            lam * r ^ 3 + (1 / 2 : ℝ) * (r - x) ^ 2 ≤
              lam * u ^ 3 + (1 / 2 : ℝ) * (u - x) ^ 2 := by
          linarith
        rw [hr_value, hu_value]
        exact_mod_cast hmain
      · have hx_nonpos : x ≤ 0 := le_of_not_gt hx
        have hr_eq : r = 0 := by
          simp [r, hx]
        -- For `x ≤ 0`, the feasible boundary point `0` beats every `u ≥ 0`.
        have hy3 : 0 ≤ u ^ 3 := by
          positivity
        have hmain :
            lam * r ^ 3 + (1 / 2 : ℝ) * (r - x) ^ 2 ≤
              lam * u ^ 3 + (1 / 2 : ℝ) * (u - x) ^ 2 := by
          rw [hr_eq]
          nlinarith [hy3, hlam, hu, hx_nonpos]
        rw [hr_value, hu_value]
        exact_mod_cast hmain
    · have htop : proximal_objective (nonnegative_cubic_penalty lam) x u = ⊤ := by
        -- Outside `[0, ∞)`, the indicator makes the objective infinite.
        calc
          proximal_objective (nonnegative_cubic_penalty lam) x u
              = ⊤ + ((((1 / 2 : ℝ) * ‖u - x‖ ^ (2 : ℕ)) : ℝ) : EReal) := by
                  simp [proximal_objective_apply, nonnegative_cubic_penalty_apply, hu]
          _ = ⊤ := by
                rw [EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
      rw [htop]
      simp
  refine Set.eq_singleton_iff_unique_mem.2 ?_
  constructor
  · exact hr_mem
  · intro y hy
    rw [mem_proximal_mapping_iff, isMinOn_univ_iff] at hy
    rw [mem_proximal_mapping_iff, isMinOn_univ_iff] at hr_mem
    have hy_le :
        proximal_objective (nonnegative_cubic_penalty lam) x y ≤
          proximal_objective (nonnegative_cubic_penalty lam) x r := hy r
    have hr_le :
        proximal_objective (nonnegative_cubic_penalty lam) x r ≤
          proximal_objective (nonnegative_cubic_penalty lam) x y := hr_mem y
    have hr_finite : proximal_objective (nonnegative_cubic_penalty lam) x r < ⊤ := by
      rw [hr_value]
      exact EReal.coe_lt_top _
    have hy_nonneg : 0 ≤ y := by
      by_contra hy_neg
      have htop : proximal_objective (nonnegative_cubic_penalty lam) x y = ⊤ := by
        calc
          proximal_objective (nonnegative_cubic_penalty lam) x y
              = ⊤ + ((((1 / 2 : ℝ) * ‖y - x‖ ^ (2 : ℕ)) : ℝ) : EReal) := by
                  simp [proximal_objective_apply, nonnegative_cubic_penalty_apply, hy_neg]
          _ = ⊤ := by
                rw [EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
      rw [htop] at hy_le
      exact (not_le_of_gt hr_finite) hy_le
    have hy_value :
        proximal_objective (nonnegative_cubic_penalty lam) x y =
          (((lam * y ^ 3 + (1 / 2 : ℝ) * (y - x) ^ 2 : ℝ)) : EReal) := by
      simp [proximal_objective_apply, nonnegative_cubic_penalty_apply, hy_nonneg]
    by_cases hx : 0 < x
    · have hr_eq :
          r = (-1 + Real.sqrt (1 + 12 * lam * x)) / (6 * lam) := by
        simp [r, hx]
      have hroot : 3 * lam * r ^ 2 + r - x = 0 := by
        simpa [hr_eq] using nonnegative_cubic_candidate_root_eq lam x hlam hx
      have hcy :
          lam * y ^ 3 + (1 / 2 : ℝ) * (y - x) ^ 2 =
            lam * r ^ 3 + (1 / 2 : ℝ) * (r - x) ^ 2 := by
        rw [hy_value, hr_value] at hy_le hr_le
        exact_mod_cast le_antisymm hy_le hr_le
      -- Equality of the objective values forces the square factor in the gap identity to vanish.
      have hgap :
          lam * y ^ 3 + (1 / 2 : ℝ) * (y - x) ^ 2 -
              (lam * r ^ 3 + (1 / 2 : ℝ) * (r - x) ^ 2) =
            (y - r) ^ 2 * (lam * (y + 2 * r) + 1 / 2) := by
        exact nonnegative_cubic_objective_gap lam x r y hroot
      have hprod_zero : (y - r) ^ 2 * (lam * (y + 2 * r) + 1 / 2) = 0 := by
        rw [← hgap, hcy]
        ring
      have hcoef_pos : 0 < lam * (y + 2 * r) + 1 / 2 := by
        nlinarith [hlam, hy_nonneg, hr_nonneg]
      have hsquare : (y - r) ^ 2 = 0 := by
        exact Or.resolve_right (mul_eq_zero.mp hprod_zero) (ne_of_gt hcoef_pos)
      have hyr : y - r = 0 := sq_eq_zero_iff.mp hsquare
      linarith
    · have hx_nonpos : x ≤ 0 := le_of_not_gt hx
      have hr_eq : r = 0 := by
        simp [r, hx]
      have hcy :
          lam * y ^ 3 + (1 / 2 : ℝ) * (y - x) ^ 2 =
            lam * r ^ 3 + (1 / 2 : ℝ) * (r - x) ^ 2 := by
        rw [hy_value, hr_value] at hy_le hr_le
        exact_mod_cast le_antisymm hy_le hr_le
      rw [hr_eq] at hcy
      -- On the boundary branch, every term is nonnegative, so equality forces `y = 0`.
      have hy3 : 0 ≤ y ^ 3 := by
        positivity
      have hxy : 0 ≤ -y * x := by
        nlinarith [hy_nonneg, hx_nonpos]
      nlinarith [hy3, hxy, hcy, hlam]
