/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shu Miao, Zhiyan Wang, Suwan Wu, Changyu Zou, Xinyi Guo, Yunxi Duan, Wanli Ma, Zichen Wang, Yifan Bai, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.InnerProductSpace.MetricProjection
public import ReasLib.Analysis.Calculus.LSmooth
public import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Differentiability of half the squared distance

For a nonempty closed convex set in a finite-dimensional real inner product
space, the gradient of half the squared distance is the point minus its
metric projection. The first-order remainder lies between zero and half
the squared norm of the increment.

The projection residual is 1-Lipschitz, giving global 1-smoothness. The
smoothness result extends to arbitrary convex sets by taking closures and
using the convention that the infimum distance to the empty set is zero.

## References

* Amir Beck, *First-Order Methods in Optimization* (2017), Chapters 3 and 5.
* Heinz H. Bauschke and Patrick L. Combettes, *Convex Analysis and Monotone
  Operator Theory in Hilbert Spaces* (2017), Chapter 12.
-/

@[expose] public section

universe u

section

open Metric

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [CompleteSpace E]
variable (C : Set E) (hC_nonempty : C.Nonempty) (hC_closed : IsClosed C)
    (hC_convex : Convex ℝ C)

/-- In a finite-dimensional complete real inner product space, the first-order remainder of half
the squared distance to a nonempty closed convex set lies between zero and half the squared norm
of the increment. -/
theorem halfSqInfDistRemainderBound [FiniteDimensional ℝ E] (x h : E) :
    let p := projectionPoint C hC_nonempty hC_closed hC_convex x
    let r := (infDist (x + h) C) ^ (2 : ℕ) / 2 - (infDist x C) ^ (2 : ℕ) / 2 -
      inner ℝ (x - p) h
    0 ≤ r ∧ r ≤ ‖h‖ ^ (2 : ℕ) / 2 := by
  let p := projectionPoint C hC_nonempty hC_closed hC_convex x
  let p' := projectionPoint C hC_nonempty hC_closed hC_convex (x + h)
  let a : E := x - p
  let d : E := p' - p
  let r : ℝ := (infDist (x + h) C) ^ (2 : ℕ) / 2 - (infDist x C) ^ (2 : ℕ) / 2 -
    inner ℝ (x - p) h
  have hp : p ∈ C := by
    simpa [p, projectionPoint] using
      (metricProjection C hC_nonempty hC_closed hC_convex x).property
  have hp' : p' ∈ C := by
    simpa [p', projectionPoint] using
      (metricProjection C hC_nonempty hC_closed hC_convex (x + h)).property
  have hA : inner ℝ a d ≤ 0 := by
    -- The optimality condition at `x` controls the projection displacement `d`.
    simpa [a, d, p] using
      inner_sub_metricProjection_le_zero C hC_nonempty hC_closed hC_convex x p' hp'
  have hB : ‖d‖ ^ (2 : ℕ) ≤ inner ℝ (a + h) d := by
    -- The optimality condition at `x + h` gives the complementary inequality.
    have hvar :
        inner ℝ ((x + h) - p') (p - p') ≤ 0 := by
      simpa [p] using
        inner_sub_metricProjection_le_zero C hC_nonempty hC_closed hC_convex (x + h) p hp
    have hnonneg : 0 ≤ inner ℝ (a + h - d) d := by
      have hx : (x + h) - p' = a + h - d := by
        dsimp [a, d]
        abel_nf
      have hpq : p - p' = -d := by
        dsimp [d]
        abel_nf
      rw [hx, hpq, inner_neg_right] at hvar
      linarith
    have hexpanded : 0 ≤ inner ℝ (a + h) d - ‖d‖ ^ (2 : ℕ) := by
      simpa [inner_sub_left, inner_add_left, real_inner_self_eq_norm_sq] using hnonneg
    nlinarith
  have hInfx : infDist x C = ‖a‖ := by
    simpa [a, p, dist_eq_norm] using
      infDist_eq_dist_metricProjection C hC_nonempty hC_closed hC_convex x
  have hInfxh : infDist (x + h) C = ‖a + h - d‖ := by
    rw [infDist_eq_dist_metricProjection C hC_nonempty hC_closed hC_convex (x + h), dist_eq_norm]
    have hx : (x + h) - p' = a + h - d := by
      dsimp [a, d]
      abel_nf
    rw [hx]
  have hrLower : r = -inner ℝ a d + ‖h - d‖ ^ (2 : ℕ) / 2 := by
    -- Normalize the remainder to expose the coercive square term.
    dsimp [r]
    simp [a]
    rw [hInfxh, hInfx]
    have hadd : a + h - d = a + (h - d) := by
      abel_nf
    rw [hadd]
    have hsq :
        ‖a + (h - d)‖ ^ (2 : ℕ) =
          ‖a‖ ^ (2 : ℕ) + 2 * inner ℝ a h - 2 * inner ℝ a d + ‖h - d‖ ^ (2 : ℕ) := by
      calc
        ‖a + (h - d)‖ ^ (2 : ℕ) =
            ‖a‖ ^ (2 : ℕ) + 2 * inner ℝ a (h - d) + ‖h - d‖ ^ (2 : ℕ) := by
              simpa [pow_two, two_mul] using norm_add_sq_real a (h - d)
        _ = ‖a‖ ^ (2 : ℕ) + 2 * inner ℝ a h - 2 * inner ℝ a d + ‖h - d‖ ^ (2 : ℕ) := by
              rw [inner_sub_right]
              ring
    nlinarith
  have hrUpper : r = ‖h‖ ^ (2 : ℕ) / 2 - inner ℝ (a + h) d + ‖d‖ ^ (2 : ℕ) / 2 := by
    -- A second normalization isolates the term controlled by the second variational inequality.
    dsimp [r]
    simp [a]
    rw [hInfxh, hInfx]
    have hsq₁ :
        ‖a + h - d‖ ^ (2 : ℕ) =
          ‖a + h‖ ^ (2 : ℕ) - 2 * inner ℝ (a + h) d + ‖d‖ ^ (2 : ℕ) := by
      simpa [pow_two] using norm_sub_sq_real (a + h) d
    have hsq₂ :
        ‖a + h‖ ^ (2 : ℕ) =
          ‖a‖ ^ (2 : ℕ) + 2 * inner ℝ a h + ‖h‖ ^ (2 : ℕ) := by
      simpa [pow_two, two_mul] using norm_add_sq_real a h
    nlinarith
  -- The two normal forms turn the variational inequalities into the quadratic remainder bound.
  have hlower : 0 ≤ r := by
    nlinarith [hrLower, hA, sq_nonneg ‖h - d‖]
  have hupper : r ≤ ‖h‖ ^ (2 : ℕ) / 2 := by
    nlinarith [hrUpper, hB, sq_nonneg ‖d‖]
  simpa [p, r] using And.intro hlower hupper

/-- In a finite-dimensional complete real inner product space, half the squared distance to a
nonempty closed convex set has gradient equal to the point minus its metric projection. -/
theorem hasGradientAt_half_sq_infDist [FiniteDimensional ℝ E] (x : E) :
    HasGradientAt (fun y ↦ (infDist y C) ^ 2 / 2) (x - projectionPoint C hC_nonempty hC_closed hC_convex x) x := by
  rw [hasGradientAt_iff_isLittleO_nhds_zero]
  let r : E → ℝ := fun h ↦
    (infDist (x + h) C) ^ (2 : ℕ) / 2 - (infDist x C) ^ (2 : ℕ) / 2 - inner ℝ (x - projectionPoint C hC_nonempty hC_closed hC_convex x) h
  have hr_abs : ∀ h, |r h| ≤ ‖h‖ ^ (2 : ℕ) / 2 := by
    intro h
    have hrem := halfSqInfDistRemainderBound C hC_nonempty hC_closed hC_convex x h
    have hr_nonneg : 0 ≤ r h := by
      simpa [r] using hrem.1
    rw [abs_of_nonneg hr_nonneg]
    simpa [r] using hrem.2
  have hbig : r =O[nhds (0 : E)] fun h ↦ ‖h‖ ^ (2 : ℕ) := by
    -- The remainder is uniformly bounded by a quadratic norm term.
    refine Asymptotics.IsBigO.of_bound (1 / 2 : ℝ) (Filter.Eventually.of_forall ?_)
    intro h
    simpa [r, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (norm_nonneg h) _), div_eq_mul_inv,
      mul_comm, mul_left_comm, mul_assoc] using hr_abs h
  have hsmallPow : (fun h : E ↦ ‖h‖ ^ (2 : ℕ)) =o[nhds (0 : E)] fun h ↦ h := by
    simpa using (Asymptotics.isLittleO_norm_pow_id (E' := E) (n := 2) (by norm_num))
  -- Compose the quadratic bound with the standard `‖h‖² = o(‖h‖)` fact.
  simpa [r] using (hbig.trans_isLittleO hsmallPow)

-- Proof sketch: apply `HasGradientAt.gradient` to `hasGradientAt_half_sq_infDist`.
/-- In a finite-dimensional complete real inner product space, the totalized gradient of half the
squared distance to a nonempty closed convex set is the point minus its metric projection. -/
theorem gradient_half_sq_infDist_eq_sub_metricProjection [FiniteDimensional ℝ E] (x : E) :
    gradient (fun y ↦ (infDist y C) ^ 2 / 2) x = x - projectionPoint C hC_nonempty hC_closed hC_convex x := by
  -- Once the gradient witness is known, the totalized gradient agrees with it.
  exact (hasGradientAt_half_sq_infDist C hC_nonempty hC_closed hC_convex x).gradient

end

section Smoothness

open Metric
open scoped Gradient

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable [FiniteDimensional ℝ E]

-- The squared-distance gradient is the projection residual. Its nonexpansiveness yields
-- the Lipschitz gradient estimate required for smoothness.
private theorem half_sq_infDist_is_l_smooth_of_nonempty_closed
    (C : Set E) (hC_nonempty : C.Nonempty) (hC_closed : IsClosed C)
    (hC_convex : Convex ℝ C) :
    is_l_smooth_on (fun z ↦ (infDist z C) ^ 2 / 2) Set.univ 1 := by
  rw [is_l_smooth_on_iff_lipschitzOnWith_gradient]
  refine ⟨?_, ?_⟩
  · intro x _
    have hx :=
      hasGradientAt_half_sq_infDist C hC_nonempty hC_closed hC_convex x
    exact hx.differentiableAt
  · rw [lipschitzOnWith_iff_norm_sub_le]
    intro x _ y _
    rw [gradient_half_sq_infDist_eq_sub_metricProjection
        C hC_nonempty hC_closed hC_convex x,
      gradient_half_sq_infDist_eq_sub_metricProjection
        C hC_nonempty hC_closed hC_convex y]
    simpa using
      half_sq_infDist_sub_metricProjection_nonexpansive
        C hC_nonempty hC_closed hC_convex x y

-- Proof sketch: if `C = ∅`, then `Metric.infDist · C = 0`, so the function is constant. If
-- `C.Nonempty`, replace `C` by its closure; `Metric.infDist` is unchanged by closure, while
-- `closure C` is closed, nonempty, and convex, so the closed-case estimate applies.
/-- In a finite-dimensional complete real inner product space, half the squared distance
to any convex set is globally `1`-smooth. -/
theorem half_sq_infDist_is_l_smooth (C : Set E) (hC_convex : Convex ℝ C) :
    is_l_smooth_on (fun z ↦ (infDist z C) ^ 2 / 2) Set.univ 1 := by
  by_cases hC_nonempty : C.Nonempty
  · simpa [Metric.infDist_closure] using
      half_sq_infDist_is_l_smooth_of_nonempty_closed (closure C) hC_nonempty.closure
        isClosed_closure hC_convex.closure
  · rw [Set.not_nonempty_iff_eq_empty.mp hC_nonempty]
    rw [is_l_smooth_on_iff_lipschitzOnWith_gradient]
    refine ⟨?_, ?_⟩
    · intro x _
      simp [Metric.infDist_empty]
    · rw [lipschitzOnWith_iff_norm_sub_le]
      intro x _ y _
      simp [Metric.infDist_empty]


end Smoothness
