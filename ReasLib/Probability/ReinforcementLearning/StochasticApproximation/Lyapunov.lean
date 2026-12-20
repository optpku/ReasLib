/-
Source: https://github.com/ShangtongZhang/rl-theory-in-lean
See LICENSES/LeanRLTheory.LICENSE for the MIT terms.
-/

/-
SPDX-License-Identifier: MIT
SPDX-FileCopyrightText: 2025 Shangtong Zhang <shangtong.zhang.cs@gmail.com>
Authors: Shangtong Zhang
-/
import ReasLib.Probability.ReinforcementLearning.Defs
import ReasLib.Probability.ReinforcementLearning.Data.Real.Basic
import ReasLib.Analysis.Normed.Group.Square
import ReasLib.Probability.ReinforcementLearning.StochasticApproximation.LpSpace

/-!
# Lyapunov conditions for stochastic approximation

On Euclidean spaces, the candidate conditions on a potential and vector field
are separate from decrease along a self-map around its fixed points.
The half squared ℓᵖ norm and its coordinate field give a candidate for `p ≥ 2`.
-/

open ENNReal NNReal Real Finset Filter Asymptotics RLTheory
open scoped Topology InnerProductSpace RealInnerProductSpace Gradient


namespace StochasticApproximation

variable {d : ℕ}

/-- A Lyapunov candidate consists of laws for a potential `φ` and a supplied vector field `φ'`.
The potential is nonnegative, vanishes exactly at the origin, and satisfies a one-sided
quadratic upper model with linear term given by `φ'`. The laws also require the radial
pairing to be proportional to `φ`, bound the sum of absolute coordinate products, and
compare `√(φ x)` with the Euclidean norm in both directions. -/
class LyapunovCandidate (φ : E d → ℝ) (φ' : E d → E d) where
  nonneg :  ∀ x, 0 ≤ φ x
  zero : ∀ z, z = 0 ↔ φ z = 0
  smooth :
    ∃ L, 0 ≤ L ∧ ∀ (x y : E d), φ y ≤ φ x + ⟪φ' x, y - x⟫ + L / 2 * ‖y - x‖ ^ 2
  inner_grad_eq : ∃ C, 0 ≤ C ∧ ∀ x, ⟪φ' x, x⟫ = C * φ x
  inner_grad_le' : ∃ C, 0 ≤ C ∧ ∀ x y,
    ∑ i, |φ' x i| * |y i| ≤ C * √(φ x) * √(φ y)
  norm_le : ∃ C, 0 ≤ C ∧ ∀ x, ‖x‖ ≤ C * √(φ x)
  le_norm : ∃ C, 0 ≤ C ∧ ∀ x, √(φ x) ≤ C * ‖x‖

/-- The Euclidean pairing of the supplied field `φ' x` with `y` is bounded above by
`C * √(φ x) * √(φ y)` for a single nonnegative constant `C` and all `x` and `y`. -/
lemma LyapunovCandidate.inner_grad_le {φ : E d → ℝ} {φ' : E d → E d}
  (h : LyapunovCandidate φ φ') :
  ∃ C, 0 ≤ C ∧ ∀ x y, ⟪φ' x, y⟫ ≤ C * √(φ x) * √(φ y) := by
  obtain ⟨C, hCpos, hC⟩ := h.inner_grad_le'
  use C
  use hCpos
  intro x y
  simp only [PiLp.inner_apply]
  apply LE.le.trans ?_ (hC x y)
  apply sum_le_sum
  intro i hi
  simpa [RCLike.inner_apply, mul_comm] using le_abs_self ((φ' x) i * y i)

/-- For every fixed point `z` of `f` and every `x`, the pairing of the supplied field
`φ' (x - z)` with the drift `f x - x` is at most `-η * φ (x - z)` for a single
strictly positive rate `η`. -/
class DecreaseAlong (φ : E d → ℝ) (φ' : E d → E d) (f : E d → E d) where
  decrease : ∃ η, 0 < η ∧ ∀ z, z = f z →
    ∀ x, ⟪φ' (x - z), f x - x⟫ ≤ - η * φ (x - z)

/-- The potential `φ` and supplied field `φ'` satisfy the Lyapunov candidate laws
and the decrease condition for `f` around its fixed points. -/
class LyapunovFunction (φ : E d → ℝ) (φ' : E d → E d) (f : E d → E d) extends
  LyapunovCandidate φ φ', DecreaseAlong φ φ' f

/-- View a Euclidean vector as an ℓᵖ vector with the same coordinates. -/
abbrev toLpSpace (p : ℕ) (x : E d) : LpSpace p d := WithLp.toLp p x.ofLp

/-- Half the squared ℓᵖ norm of a Euclidean vector, evaluated on its unchanged coordinates. -/
noncomputable abbrev half_sq_Lp_euclidean (p : ℕ) (x : E d) : ℝ :=
  half_sq_Lp (toLpSpace p x)

/-- The ℓᵖ coordinate field for the half squared norm, transported back to Euclidean space
by `toL2`. Its coordinate `i` is `‖toLpSpace p x‖ ^ (2 - (p : ℝ)) *
|x i| ^ ((p : ℝ) - 2) * x i`. -/
noncomputable abbrev half_sq_Lp_euclidean' (p : ℕ) (x : E d) : E d :=
  toL2 (half_sq_Lp' (toLpSpace p x))

/-- For each natural exponent `p ≥ 2`, the half squared ℓᵖ norm and its transported
coordinate field satisfy the Lyapunov candidate laws on Euclidean space. -/
lemma lyapunovCandidate_half_sq_Lp {p : ℕ} (hp : 2 ≤ p) :
  LyapunovCandidate (half_sq_Lp_euclidean (d := d) p) (half_sq_Lp_euclidean' p) := by
  have : Fact (1 ≤ (p : ℝ≥0∞)) := by apply Fact.mk (by simp; linarith)
  have hsqrt (x : E d) : √(half_sq_Lp_euclidean p x) = (√2)⁻¹ * ‖toLpSpace p x‖ := by
    unfold half_sq_Lp_euclidean half_sq_Lp
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (norm_nonneg _), one_div, Real.sqrt_inv]
  constructor
  case nonneg =>
    intro x
    unfold half_sq_Lp_euclidean half_sq_Lp
    positivity
  case zero =>
    intro x
    simp [half_sq_Lp_euclidean, half_sq_Lp, toLpSpace]
  case inner_grad_eq =>
    refine ⟨2, by norm_num, ?_⟩
    intro x
    calc
      ⟪half_sq_Lp_euclidean' p x, x⟫ = ‖toLpSpace p x‖ ^ 2 :=
        inner_gradient_half_sq_Lp_self (by omega) (toLpSpace p x)
      _ = 2 * half_sq_Lp_euclidean p x := by simp [half_sq_Lp_euclidean, half_sq_Lp]
  case inner_grad_le' =>
    refine ⟨2, by norm_num, ?_⟩
    intro x y
    calc
      _ ≤ ‖toLpSpace p x‖ * ‖toLpSpace p y‖ :=
        inner_abs_gradient_half_sq_Lp_le hp (toLpSpace p x) (toLpSpace p y)
      _ = 2 * √(half_sq_Lp_euclidean p x) * √(half_sq_Lp_euclidean p y) := by
        rw [hsqrt, hsqrt]
        ring_nf
        norm_num [← pow_two, Real.sq_sqrt]
        ring
  case norm_le =>
    obtain ⟨C, hCnonneg, hC⟩ := L2_le_Lp (d := d) hp
    refine ⟨√2 * C, by positivity, ?_⟩
    intro x
    calc
      ‖x‖ ≤ C * ‖toLpSpace p x‖ := hC (toLpSpace p x)
      _ = √2 * C * √(half_sq_Lp_euclidean p x) := by
        rw [hsqrt]
        field_simp
  case le_norm =>
    refine ⟨(√2)⁻¹, by positivity, ?_⟩
    intro x
    rw [hsqrt]
    exact mul_le_mul_of_nonneg_left (Lp_le_L2 (x := toLpSpace p x) hp) (by positivity)
  case smooth =>
    have hp1 : 0 ≤ (p : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast (show 1 ≤ p by omega))
    refine ⟨p - 1, hp1, ?_⟩
    intro x y
    have hnorm : ‖toLpSpace p (y - x)‖ ≤ ‖y - x‖ := Lp_le_L2 hp
    calc
      _ ≤ half_sq_Lp_euclidean p x + ⟪half_sq_Lp_euclidean' p x, y - x⟫ +
          (p - 1) * half_sq_Lp_euclidean p (y - x) :=
        smooth_half_sq_Lp hp (toLpSpace p x) (toLpSpace p y)
      _ ≤ _ := by
        have hpow := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
        have hscaled := mul_le_mul_of_nonneg_left hpow (div_nonneg hp1 (by norm_num : (0 : ℝ) ≤ 2))
        simpa only [half_sq_Lp_euclidean, half_sq_Lp, div_eq_mul_inv, one_mul, mul_assoc] using
          add_le_add (le_refl (half_sq_Lp_euclidean p x + ⟪half_sq_Lp_euclidean' p x, y - x⟫)) hscaled

end StochasticApproximation
