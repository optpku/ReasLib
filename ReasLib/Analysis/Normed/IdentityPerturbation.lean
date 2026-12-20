/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Yi Yuan, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import ReasLib.Analysis.MetricSpace.Contraction

/-!
# Lipschitz perturbations of the identity

A perturbation that fixes the origin and is `1/2`-Lipschitz on an open
Euclidean ball of radius `r` gives an injective map `x ↦ x + g x`. Its image
contains the concentric open ball of radius `r / 2`. The range inclusion
comes from solving for each preimage by a contraction on a smaller closed ball.

## References

* Terence Tao, *Analysis II*, Section 6.6.
-/

namespace ReasLib

/-- On an open Euclidean ball of positive radius `r` centered at zero, if `g` vanishes at zero
and satisfies `‖g x - g y‖ ≤ (1 / 2) * ‖x - y‖` for every pair of points in the ball,
then `x ↦ x + g x` is injective and its range contains the open ball of radius `r / 2`
centered at zero. -/
public theorem injective_add_of_half_lipschitz_on_ball
    {n : ℕ} {r : ℝ}
    (hr : 0 < r)
    (g : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r → EuclideanSpace ℝ (Fin n))
    (hzero : g ⟨0, Metric.mem_ball_self hr⟩ = 0)
    (hcontract :
      ∀ x y : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r,
        ‖g x - g y‖ ≤ (1 / 2 : ℝ) * ‖(x : EuclideanSpace ℝ (Fin n)) - (y : EuclideanSpace ℝ (Fin n))‖) :
    Function.Injective
        (fun x : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r =>
          (x : EuclideanSpace ℝ (Fin n)) + g x) ∧
      Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (r / 2) ⊆
        Set.range
          (fun x : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r =>
            (x : EuclideanSpace ℝ (Fin n)) + g x) := by
  let E := EuclideanSpace ℝ (Fin n)
  constructor
  · intro x y hxy
    have hsub :
        ((x : E) - (y : E)) = g y - g x := by
      have hsub' :
          ((x : E) + g x) - ((y : E) + g x) = ((y : E) + g y) - ((y : E) + g x) := by
        simpa using congrArg (fun z : E => z - ((y : E) + g x)) hxy
      calc
        ((x : E) - (y : E)) = ((x : E) + g x) - ((y : E) + g x) := by
          abel_nf
        _ = ((y : E) + g y) - ((y : E) + g x) := hsub'
        _ = g y - g x := by
          abel_nf
    have hle :
        ‖(x : E) - (y : E)‖ ≤ (1 / 2 : ℝ) * ‖(x : E) - (y : E)‖ := by
      calc
        ‖(x : E) - (y : E)‖ = ‖g y - g x‖ := congrArg (fun z : E => ‖z‖) hsub
        _ = ‖g x - g y‖ := norm_sub_rev _ _
        _ ≤ (1 / 2 : ℝ) * ‖(x : E) - (y : E)‖ := hcontract x y
    have hnorm_zero : ‖(x : E) - (y : E)‖ = 0 := by
      nlinarith [norm_nonneg ((x : E) - (y : E)), hle]
    have hxy_val : (x : E) = (y : E) := by
      exact sub_eq_zero.mp (norm_eq_zero.mp hnorm_zero)
    exact Subtype.ext (by simpa using hxy_val)
  · intro y hy
    have hy_norm : ‖y‖ < r / 2 := by
      simpa [Metric.mem_ball, dist_eq_norm] using hy
    let ρ : ℝ := (2 * ‖y‖ + r) / 2
    have htwo_y_lt_r : 2 * ‖y‖ < r := by
      nlinarith [hy_norm]
    have hρ_lt_r : ρ < r := by
      dsimp [ρ]
      nlinarith [htwo_y_lt_r]
    have hρ_nonneg : 0 ≤ ρ := by
      dsimp [ρ]
      nlinarith [norm_nonneg y, hr]
    have htwo_y_le_ρ : 2 * ‖y‖ ≤ ρ := by
      dsimp [ρ]
      nlinarith [htwo_y_lt_r]
    have hy_le_half_ρ : ‖y‖ ≤ ρ / 2 := by
      nlinarith [htwo_y_le_ρ]
    let toBall : Metric.closedBall (0 : E) ρ → Metric.ball (0 : E) r :=
      fun x => ⟨x, Metric.closedBall_subset_ball hρ_lt_r x.property⟩
    let zeroBall : Metric.ball (0 : E) r := ⟨0, Metric.mem_ball_self hr⟩
    have hg_norm_bound :
        ∀ x : Metric.closedBall (0 : E) ρ,
          ‖g (toBall x)‖ ≤ (1 / 2 : ℝ) * ‖(x : E)‖ := by
      intro x
      simpa [zeroBall, hzero] using hcontract (toBall x) zeroBall
    have haffine_mem_closedBall :
        ∀ x : Metric.closedBall (0 : E) ρ,
          y - g (toBall x) ∈ Metric.closedBall (0 : E) ρ := by
      intro x
      have hx_closed : ‖(x : E)‖ ≤ ρ := by
        have hx_dist : dist (x : E) (0 : E) ≤ ρ := x.property
        simpa only [dist_zero_right] using hx_dist
      have hgx : ‖g (toBall x)‖ ≤ (1 / 2 : ℝ) * ‖(x : E)‖ := hg_norm_bound x
      have hgx_half_ρ : ‖g (toBall x)‖ ≤ ρ / 2 := by
        nlinarith [hgx, hx_closed]
      have hnorm_le : ‖y - g (toBall x)‖ ≤ ρ := by
        have hsum : ‖y‖ + ‖g (toBall x)‖ ≤ ρ := by
          nlinarith [hy_le_half_ρ, hgx_half_ρ]
        exact le_trans (norm_sub_le y (g (toBall x))) hsum
      simpa [Metric.mem_closedBall, dist_eq_norm] using hnorm_le
    let T : Metric.closedBall (0 : E) ρ → Metric.closedBall (0 : E) ρ :=
      fun x => ⟨y - g (toBall x), haffine_mem_closedBall x⟩
    have hT_contraction :
        ∀ x z : Metric.closedBall (0 : E) ρ,
          dist (T x) (T z) ≤ (1 / 2 : ℝ) * dist x z := by
      intro x z
      have hdist_eq :
          dist (T x) (T z) = ‖g (toBall x) - g (toBall z)‖ := by
        change ‖(y - g (toBall x)) - (y - g (toBall z))‖ = ‖g (toBall x) - g (toBall z)‖
        have hsub :
            (y - g (toBall x)) - (y - g (toBall z)) = g (toBall z) - g (toBall x) := by
          abel_nf
        rw [hsub]
        exact norm_sub_rev _ _
      calc
        dist (T x) (T z) = ‖g (toBall x) - g (toBall z)‖ := hdist_eq
        _ ≤ (1 / 2 : ℝ) * dist x z := by
          change ‖g (toBall x) - g (toBall z)‖ ≤ (1 / 2 : ℝ) * ‖(x : E) - (z : E)‖
          exact hcontract (toBall x) (toBall z)
    have hT_strict :
        ∃ c : ℝ, 0 ≤ c ∧ c < 1 ∧
          ∀ x z : Metric.closedBall (0 : E) ρ, dist (T x) (T z) ≤ c * dist x z := by
      refine ⟨(1 / 2 : ℝ), by norm_num, by norm_num, ?_⟩
      intro x z
      exact hT_contraction x z
    have hclosedBall_nonempty : Nonempty (Metric.closedBall (0 : E) ρ) :=
      ⟨⟨0, Metric.mem_closedBall_self hρ_nonneg⟩⟩
    have hfixed_unique :
        ∃! x : Metric.closedBall (0 : E) ρ, Function.IsFixedPt T x := by
      exact
        (contraction_mapping_theorem T hT_strict).2 hclosedBall_nonempty
          (inferInstance : CompleteSpace (Metric.closedBall (0 : E) ρ))
    rcases hfixed_unique with ⟨xfix, hxfix, -⟩
    have hxfix_val : (T xfix : E) = (xfix : E) := by
      exact congrArg Subtype.val hxfix
    have hxfix_eq : y - g (toBall xfix) = (xfix : E) := by
      simpa [T] using hxfix_val
    have hy_eq : y = (xfix : E) + g (toBall xfix) := by
      calc
        y = (y - g (toBall xfix)) + g (toBall xfix) := by
          simp [sub_eq_add_neg, add_assoc]
        _ = (xfix : E) + g (toBall xfix) := by
          rw [hxfix_eq]
    refine ⟨toBall xfix, ?_⟩
    calc
      ((toBall xfix : Metric.ball (0 : E) r) : E) + g (toBall xfix) = (xfix : E) + g (toBall xfix) := by
        rfl
      _ = y := hy_eq.symm

end ReasLib
