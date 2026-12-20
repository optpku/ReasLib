/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shu Miao, Zhiyan Wang, Suwan Wu, Changyu Zou, Xinyi Guo, Yunxi Duan, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Algorithms.ProximalGradient.Iteration
public import ReasLib.Optimization.Algorithms.Acceleration
import Mathlib.Tactic.Module

/-!
# V-FISTA iterates and residuals

V-FISTA takes a proximal-gradient step from the extrapolated point and adds
fixed momentum along the displacement between successive primal iterates.
Both sequences start at the same point, and the momentum is `(t - 1) / (t + 1)`
with `t = √(L_f / σ)`.

The residual relative to a reference point is the primal displacement from that
point plus `t + 1` times the extrapolation displacement. The module proves this
identity and the initialization and successor equations for both sequences.

## References

* Amir Beck, *First-Order Methods in Optimization* (2017), Chapter 10.
-/

@[expose] public section

noncomputable section

universe u

open PosReal
open scoped Gradient

section

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]
variable (f : E → ℝ) (g : E → EReal)
variable [IsProperExtendedRealFunction g] [Fact (LowerSemicontinuous g)]
  [Fact (is_convex_function g)]

-- Preserve reduction of the two exposed iterate families through the private recursion.
set_option backward.privateInPublic true in
/-- The internal recursive pair implementing the mutually defined V-FISTA sequences
`(x^k, y^k)`. -/
private def vfista_state
    (x0 : E) (Lf σ : PosReal) :
    ℕ → E × E
  | 0 => (x0, x0)
  | k + 1 =>
      let (xk, yk) := vfista_state x0 Lf σ k
      let xNext := T[Lf; f, g] yk
      let β := vfista_momentum Lf σ
      (xNext, xNext + β • (xNext - xk))

-- The exposed primal iterate reduces through the private paired recursion.
set_option backward.privateInPublic true in
set_option backward.privateInPublic.warn false in
/-- The primal V-FISTA iterate family `x^k`, with `x^0 = y^0 = x0`,
`x^(k+1) = prox_(1 / L_f g) (y^k - (1 / L_f) ∇ f(y^k))`, and the companion extrapolated sequence
`y^k` defined by the fixed momentum coefficient `((√(L_f / σ) - 1) / (√(L_f / σ) + 1))`. -/
def vfista_x
    (x0 : E) (Lf σ : PosReal) (k : ℕ) : E :=
  (vfista_state f g x0 Lf σ k).1

-- The exposed extrapolated iterate reduces through the same private paired recursion.
set_option backward.privateInPublic true in
set_option backward.privateInPublic.warn false in
/-- The extrapolated V-FISTA point `y^k`. -/
def vfista_y
    (x0 : E) (Lf σ : PosReal) (k : ℕ) : E :=
  (vfista_state f g x0 Lf σ k).2

-- Proof sketch: unfold the internal recursive pair at the base index `0`; the first component is
-- definitionally `x0`.
/-- The initial primal V-FISTA iterate satisfies `x^0 = x0`. -/
@[simp] theorem vfista_x_zero
    (x0 : E) (Lf σ : PosReal) :
    vfista_x f g x0 Lf σ 0 = x0 := by
  -- At index `0`, the internal state is definitionally `(x0, x0)`.
  rfl

-- Proof sketch: unfold the internal recursive pair at the base index `0`; the second component is
-- definitionally `x0`.
/-- The initial extrapolated V-FISTA point satisfies `y^0 = x^0 = x0`. -/
@[simp] theorem vfista_y_zero
    (x0 : E) (Lf σ : PosReal) :
    vfista_y f g x0 Lf σ 0 = x0 := by
  -- At index `0`, the second projection of the internal state is also `x0`.
  rfl

-- Proof sketch: unfold the internal recursive pair at `k + 1`; the first component of the
-- successor pair is definitionally the prox-gradient update at the previous extrapolated point
-- `y^k`.
/-- Each V-FISTA successor iterate satisfies
`x^(k+1) = prox_(1 / L_f g) (y^k - (1 / L_f) ∇ f(y^k))`. -/
theorem vfista_x_succ
    (x0 : E) (Lf σ : PosReal) (k : ℕ) :
    vfista_x f g x0 Lf σ (k + 1) =
      T[Lf; f, g] (vfista_y f g x0 Lf σ k) :=
  by
  -- Unfold one recursive step; the first projection is the prox-gradient update at `y^k`.
  rfl

-- Proof sketch: unfold the internal recursive pair at `k + 1`; the second component of the
-- successor pair is definitionally `x^(k+1) + β (x^(k+1) - x^k)` with
-- `β = vfista_momentum Lf σ`.
/-- Each extrapolated V-FISTA point satisfies
`y^(k+1) = x^(k+1) + ((√(L_f / σ) - 1) / (√(L_f / σ) + 1)) (x^(k+1) - x^k)`. -/
theorem vfista_y_succ
    (x0 : E) (Lf σ : PosReal) (k : ℕ) :
    vfista_y f g x0 Lf σ (k + 1) =
      vfista_x f g x0 Lf σ (k + 1) +
        vfista_momentum Lf σ •
          (vfista_x f g x0 Lf σ (k + 1) - vfista_x f g x0 Lf σ k) := by
  -- Unfold one recursive step; the second projection is exactly the affine extrapolation formula.
  rfl

end

section

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]

variable {f : E → ℝ} {g : E → EReal} {XStar : Set E} {FOpt : ℝ}
variable {Lf σ : PosReal}
variable {x0 xStar : E}

/-- The V-FISTA residual relative to `xStar` is `x0 - xStar` at zero and
`t • x^(k+1) - (xStar + (t - 1) • x^k)` at a successor, where `t = √(Lf / σ)`. -/
def vfista_residual_to_optimum
    [IsProperExtendedRealFunction g]
    [Fact (LowerSemicontinuous g)] [Fact (is_convex_function g)]
    (xStar : E) : ℕ → E
  | 0 => x0 - xStar
  | k + 1 =>
      (Real.sqrt (condition_number (toNNReal Lf) σ)) • vfista_x f g x0 Lf σ (k + 1) -
        (xStar + ((Real.sqrt (condition_number (toNNReal Lf) σ)) - 1) • vfista_x f g x0 Lf σ k)

/-- The V-FISTA residual is the primal displacement from `xStar` plus `t + 1` times the
extrapolation displacement. -/
lemma vfista_residual_to_optimum_eq
    [IsProperExtendedRealFunction g]
    [Fact (LowerSemicontinuous g)] [Fact (is_convex_function g)]
    (xStar : E) (k : ℕ) :
    vfista_x f g x0 Lf σ k - xStar +
        ((Real.sqrt (condition_number (toNNReal Lf) σ)) + 1) • (vfista_y f g x0 Lf σ k - vfista_x f g x0 Lf σ k) =
      @vfista_residual_to_optimum
        E _ _ _ f g Lf σ x0 _ _ _ xStar k := by
  cases k with
  | zero =>
      -- At the base index, `y^0 = x^0 = x0`, so the extrapolation term vanishes.
      simp [vfista_residual_to_optimum]
  | succ k =>
      have ht_nonneg : 0 ≤ (Real.sqrt (condition_number (toNNReal Lf) σ)) := Real.sqrt_nonneg _
      have ht_add_pos : 0 < (Real.sqrt (condition_number (toNNReal Lf) σ)) + 1 := by
        linarith
      have ht_add_ne : (Real.sqrt (condition_number (toNNReal Lf) σ)) + 1 ≠ 0 := ht_add_pos.ne'
      have hmomentum :
          vfista_momentum Lf σ = ((Real.sqrt (condition_number (toNNReal Lf) σ)) - 1) / ((Real.sqrt (condition_number (toNNReal Lf) σ)) + 1) := by
        have hmomentum' := vfista_momentum_eq Lf σ
        simp [condition_number_eq, PosReal.coe_toNNReal] at hmomentum' ⊢
      have hcoef :
          ((Real.sqrt (condition_number (toNNReal Lf) σ)) + 1) * (((Real.sqrt (condition_number (toNNReal Lf) σ)) - 1) * ((Real.sqrt (condition_number (toNNReal Lf) σ)) + 1)⁻¹) = (Real.sqrt (condition_number (toNNReal Lf) σ)) - 1 := by
        field_simp [ht_add_ne]
      -- Expand the V-FISTA extrapolation once and collapse the scalar coefficient.
      rw [vfista_y_succ f g x0 Lf σ k, hmomentum, div_eq_mul_inv]
      -- The remaining identity is pure affine algebra in the Hilbert space.
      rw [smul_sub, smul_add]
      simp_rw [smul_smul]
      rw [hcoef]
      simp [vfista_residual_to_optimum, sub_eq_add_neg, add_assoc]
      module

/-- The square of the V-FISTA parameter `t = √κ` is the curvature ratio `Lf / σ`. -/
lemma vfista_t_sq_eq_ratio :
    (Real.sqrt (condition_number (toNNReal Lf) σ)) ^ (2 : ℕ) = (Lf : ℝ) / (σ : ℝ) := by
  have hκ_nonneg : 0 ≤ (condition_number (toNNReal Lf) σ) :=
    condition_number_nonneg (toNNReal Lf) σ
  -- Expand `κ = L_f / σ` after eliminating the outer square root.
  calc
    (Real.sqrt (condition_number (toNNReal Lf) σ)) ^ (2 : ℕ) = (condition_number (toNNReal Lf) σ) := by
      simpa [pow_two] using Real.sq_sqrt hκ_nonneg
    _ = (Lf : ℝ) / (σ : ℝ) := by
      simp [condition_number_eq, PosReal.coe_toNNReal]

end

end
