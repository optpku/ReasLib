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
public import ReasLib.Optimization.Proximal.Indicator
public import ReasLib.Optimization.Proximal.Quadratic
public import ReasLib.Analysis.Convex.ExtendedIndicator
public import ReasLib.Analysis.Convex.ProperFunction
public import Mathlib.Algebra.Order.Group.PosPart
public import Mathlib.Analysis.Normed.Group.Real

/-!
# Proximal mappings of constrained scalar linear penalties

For the linear penalty `u ↦ μ * u` restricted to the nonnegative ray,
the unique proximal point at `x` is `max (x - μ) 0`. With a finite upper
bound, the proximal point is the projection of `x - μ` onto the interval
between zero and that bound. An infinite upper bound recovers the ray
formula. Both results allow any real slope.

## References

* Amir Beck, *First-Order Methods in Optimization* (2017), Chapter 6.
-/

@[expose] public section

noncomputable section

/-- The scalar penalty `x ↦ μ x` on the nonnegative ray and `∞` on the negative ray. -/
def nonnegative_linear_penalty (mu : ℝ) : ℝ → EReal :=
  extendedIndicator (Set.Ici (0 : ℝ)) + Real.toEReal ∘ fun x ↦ mu * x

/-- Evaluating the nonnegative linear penalty gives its piecewise finite/`∞` formula. -/
@[simp] theorem nonnegative_linear_penalty_apply (mu x : ℝ) :
    nonnegative_linear_penalty mu x =
      if 0 ≤ x then ((mu * x : ℝ) : EReal) else ⊤ := by
  by_cases hx : 0 ≤ x
  · simp [nonnegative_linear_penalty, extendedIndicator, hx]
  · calc
      nonnegative_linear_penalty mu x = ⊤ + (((mu * x : ℝ) : EReal)) := by
        have hx' : x ∈ Set.Iio (0 : ℝ) := by simpa using hx
        simp [nonnegative_linear_penalty, extendedIndicator, hx', EReal.coe_mul]
      _ = ⊤ := by rw [EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
      _ = if 0 ≤ x then ((mu * x : ℝ) : EReal) else ⊤ := by simp [hx]

/-- The nonnegative linear penalty is proper: it never equals `-∞` and it is finite at `0`. -/
@[instance] theorem isProper_nonnegative_linear_penalty (mu : ℝ) :
    IsProperExtendedRealFunction (nonnegative_linear_penalty mu) := by
  refine ⟨?_, ?_⟩
  · intro x
    by_cases hx : 0 ≤ x
    · rw [nonnegative_linear_penalty_apply, ite_eq_left hx, EReal.coe_mul]
      exact EReal.coe_ne_bot _
    · simp [nonnegative_linear_penalty_apply, hx]
  · refine ⟨0, ?_⟩
    rw [mem_effective_domain]
    simp [nonnegative_linear_penalty_apply]

/-- The proximal mapping of the linear penalty on the nonnegative ray is the singleton `{(x - μ)⁺}` for every real coefficient μ. -/
theorem prox_nonnegative_linear_penalty_eq_singleton_posPart_sub (mu x : ℝ) :
    prox[nonnegative_linear_penalty mu] x = {(x - mu)⁺} := by
  let c := (x - mu)⁺
  have hc_nonneg : 0 ≤ c := by
    simpa [c] using posPart_nonneg (x - mu)
  have hc_value :
      proximal_objective (nonnegative_linear_penalty mu) x c =
        (((mu * c + (1 / 2 : ℝ) * (c - x) ^ 2 : ℝ)) : EReal) := by
    -- The candidate lies on the feasible ray, so the proximal objective is finite there.
    simp [proximal_objective_apply, nonnegative_linear_penalty_apply, hc_nonneg]
  have hc_mem : c ∈ prox[nonnegative_linear_penalty mu] x := by
    rw [mem_proximal_mapping_iff, isMinOn_univ_iff]
    intro u
    by_cases hu : 0 ≤ u
    · have hu_value :
          proximal_objective (nonnegative_linear_penalty mu) x u =
            (((mu * u + (1 / 2 : ℝ) * (u - x) ^ 2 : ℝ)) : EReal) := by
        simp [proximal_objective_apply, nonnegative_linear_penalty_apply, hu]
      by_cases hx : mu ≤ x
      · have hc_eq : c = x - mu := by
          simp [c, hx]
        -- On the interior branch, complete the square around the unconstrained minimizer `x - μ`.
        have hmain :
            mu * c + (1 / 2 : ℝ) * (c - x) ^ 2 ≤
              mu * u + (1 / 2 : ℝ) * (u - x) ^ 2 := by
          rw [hc_eq]
          nlinarith [sq_nonneg (u - (x - mu))]
        rw [hc_value, hu_value]
        exact_mod_cast hmain
      · have hx' : x < mu := lt_of_not_ge hx
        have hc_eq : c = 0 := by
          simp [c, le_of_lt hx']
        -- When `x < μ`, the boundary point `0` is optimal on the feasible ray.
        have hmain :
            mu * c + (1 / 2 : ℝ) * (c - x) ^ 2 ≤
              mu * u + (1 / 2 : ℝ) * (u - x) ^ 2 := by
          rw [hc_eq]
          nlinarith [sq_nonneg u]
        rw [hc_value, hu_value]
        exact_mod_cast hmain
    · have htop : proximal_objective (nonnegative_linear_penalty mu) x u = ⊤ := by
        -- Outside the feasible ray, the indicator part forces the objective to `⊤`.
        calc
          proximal_objective (nonnegative_linear_penalty mu) x u
              = ⊤ + ((((1 / 2 : ℝ) * ‖u - x‖ ^ (2 : ℕ)) : ℝ) : EReal) := by
                  simp [proximal_objective_apply, nonnegative_linear_penalty_apply, hu]
          _ = ⊤ := by
                rw [EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
      rw [htop]
      simp
  refine Set.eq_singleton_iff_unique_mem.2 ?_
  constructor
  · exact hc_mem
  · intro y hy
    rw [mem_proximal_mapping_iff, isMinOn_univ_iff] at hy
    rw [mem_proximal_mapping_iff, isMinOn_univ_iff] at hc_mem
    have hy_le :
        proximal_objective (nonnegative_linear_penalty mu) x y ≤
          proximal_objective (nonnegative_linear_penalty mu) x c := hy c
    have hc_le :
        proximal_objective (nonnegative_linear_penalty mu) x c ≤
          proximal_objective (nonnegative_linear_penalty mu) x y := hc_mem y
    have hc_finite : proximal_objective (nonnegative_linear_penalty mu) x c < ⊤ := by
      rw [hc_value]
      exact EReal.coe_lt_top _
    have hy_nonneg : 0 ≤ y := by
      by_contra hy_neg
      have htop : proximal_objective (nonnegative_linear_penalty mu) x y = ⊤ := by
        calc
          proximal_objective (nonnegative_linear_penalty mu) x y
              = ⊤ + ((((1 / 2 : ℝ) * ‖y - x‖ ^ (2 : ℕ)) : ℝ) : EReal) := by
                  simp [proximal_objective_apply, nonnegative_linear_penalty_apply, hy_neg]
          _ = ⊤ := by
                rw [EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
      rw [htop] at hy_le
      exact (not_le_of_gt hc_finite) hy_le
    have hy_value :
        proximal_objective (nonnegative_linear_penalty mu) x y =
          (((mu * y + (1 / 2 : ℝ) * (y - x) ^ 2 : ℝ)) : EReal) := by
      simp [proximal_objective_apply, nonnegative_linear_penalty_apply, hy_nonneg]
    by_cases hx : mu ≤ x
    · have hc_eq : c = x - mu := by
        simp [c, hx]
      -- Equality of the objective values forces the completed square to vanish.
      have hcy :
          (mu * y + (1 / 2 : ℝ) * (y - x) ^ 2 : ℝ) =
            mu * c + (1 / 2 : ℝ) * (c - x) ^ 2 := by
        rw [hy_value, hc_value] at hy_le hc_le
        exact_mod_cast le_antisymm hy_le hc_le
      rw [hc_eq] at hcy
      nlinarith [sq_nonneg (y - (x - mu))]
    · have hx' : x < mu := lt_of_not_ge hx
      have hc_eq : c = 0 := by
        simp [c, le_of_lt hx']
      -- On the boundary branch, equality can only happen at `0`.
      have hcy :
          (mu * y + (1 / 2 : ℝ) * (y - x) ^ 2 : ℝ) =
            mu * c + (1 / 2 : ℝ) * (c - x) ^ 2 := by
        rw [hy_value, hc_value] at hy_le hc_le
        exact_mod_cast le_antisymm hy_le hc_le
      rw [hc_eq] at hcy
      nlinarith [sq_nonneg y]

/-- The truncated linear penalty `x ↦ μ x` on `[0, α] ∩ ℝ` and `∞` outside that interval. -/
def truncated_linear_penalty (μ : ℝ) (α : ENNReal) : ℝ → EReal :=
  extendedIndicator {y : ℝ | 0 ≤ y ∧ (y : EReal) ≤ (α : EReal)} +
    fun x ↦ ((μ * x : ℝ) : EReal)

/-- Evaluating the truncated linear penalty gives the affine term plus the indicator of the
feasible interval `[0, α] ∩ ℝ`. -/
@[simp] theorem truncated_linear_penalty_apply (μ x : ℝ) (α : ENNReal) :
    truncated_linear_penalty μ α x =
      extendedIndicator {y : ℝ | 0 ≤ y ∧ (y : EReal) ≤ (α : EReal)} x + ((μ * x : ℝ) : EReal) :=
  rfl

/-- For the function `f(x) = μ x` on `[0, α] ∩ ℝ` and `∞` outside, where
`α ∈ [0, ∞]`, the proximal mapping at `x` is the singleton consisting of the projection of
`x - μ` onto `[0, α] ∩ ℝ`. -/
theorem prox_truncated_linear_penalty_eq_singleton
    (μ : ℝ) (α : ENNReal) (x : ℝ) :
    prox[truncated_linear_penalty μ α] x =
      {if α = ⊤ then max (x - μ) 0 else min (max (x - μ) 0) α.toReal} := by
  set C : Set ℝ := {y : ℝ | 0 ≤ y ∧ (y : EReal) ≤ (α : EReal)}
  have hinner (u : ℝ) : inner ℝ μ u = μ * u := by
    simpa [mul_comm] using real_inner_comm u μ
  calc
    prox[truncated_linear_penalty μ α] x
      = prox[extendedIndicator C] (x - μ) := by
          simpa [truncated_linear_penalty, C, sub_eq_add_neg, hinner, mul_comm] using
            proximal_mapping_quadratic_perturbation
              (extendedIndicator C) 0 (by norm_num) μ x
    _ = {if α = ⊤ then max (x - μ) 0 else min (max (x - μ) 0) α.toReal} := by
      simpa [C] using prox_nonnegative_interval_indicator_eq_singleton α (x - μ)
