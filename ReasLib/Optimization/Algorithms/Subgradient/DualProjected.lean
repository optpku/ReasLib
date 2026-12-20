/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shu Miao, Zhiyan Wang, Suwan Wu, Changyu Zou, Xinyi Guo, Yunxi Duan, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Constraints.Vector
public import Mathlib.Order.Filter.Extr
public import Mathlib.Basic.NNReal.Defs

/-!
# The dual projected subgradient method

At each multiplier, a primal selection rule supplies a point in the base
feasible set. For an admissible run, it is a minimizer of the corresponding
Lagrangian and the stepsizes are positive. The multiplier update adds the
stepsize times the normalized constraint vector and projects componentwise
onto the nonnegative orthant. A zero constraint vector leaves the multiplier
unchanged.

## References

* Amir Beck, *First-Order Methods in Optimization* (2017), Chapter 8.
-/

@[expose] public section

universe u

open scoped BigOperators

noncomputable section

section

variable {E : Type u} {m : ℕ}

/-- The positive-part multiplier update
`[λ + γ g(x) / ‖g(x)‖]_+`, written coordinatewise in `ℝ_+^m`. -/
def dual_projected_subgradient_multiplier_update
    (g : Fin m → E → ℝ) (γ : ℝ) (lam : Fin m → NNReal) (x : E) : Fin m → NNReal :=
  fun i ↦
    Real.toNNReal
      ((lam i : ℝ) +
        γ * dual_constraint_vector g x i /
          ‖dual_constraint_vector g x‖)

-- Proof sketch: unfold `dual_projected_subgradient_multiplier_update`; the `i`-th coordinate is
-- definitionally the coordinatewise positive part of
-- `(λ i : ℝ) + γ * g_i(x) / ‖g(x)‖`.
/-- The `i`-th coordinate of the multiplier update is the positive part of the normalized
subgradient step in that coordinate. -/
@[simp] theorem dual_projected_subgradient_multiplier_update_apply
    (g : Fin m → E → ℝ) (γ : ℝ) (lam : Fin m → NNReal) (x : E) (i : Fin m) :
    dual_projected_subgradient_multiplier_update g γ lam x i =
      Real.toNNReal
        ((lam i : ℝ) +
          γ * dual_constraint_vector g x i /
            ‖dual_constraint_vector g x‖) := by
  -- Unfold the update once; the `i`-th coordinate is definitionally the displayed formula.
  rfl

/-- Given an initial nonnegative multiplier `λ^0`, real stepsizes `γ_k`, and a supplied
selection rule `xSel` taking values in `X`, the dual projected subgradient sequence stays at
`λ^k` when `g(xSel λ^k) = 0` and otherwise takes the normalized positive-part step
`λ^{k+1} = [λ^k + γ_k g(xSel λ^k) / ‖g(xSel λ^k)‖]_+` in the Euclidean multiplier space. -/
def dual_projected_subgradient_method
    (X : Set E) (g : Fin m → E → ℝ)
    (xSel : (Fin m → NNReal) → {x // x ∈ X}) (γ : ℕ → ℝ) (lam0 : Fin m → NNReal) :
    ℕ → Fin m → NNReal
  | 0 => lam0
  | k + 1 =>
      let lamk := dual_projected_subgradient_method X g xSel γ lam0 k
      let xk := xSel lamk
      if dual_constraint_vector g (xk : E) = 0 then
        lamk
      else
        dual_projected_subgradient_multiplier_update g (γ k) lamk xk

/-- The point in `X` supplied by `xSel` at the current multiplier iterate. -/
def dual_projected_subgradient_primal_iterate
    (X : Set E) (g : Fin m → E → ℝ)
    (xSel : (Fin m → NNReal) → {x // x ∈ X}) (γ : ℕ → ℝ) (lam0 : Fin m → NNReal)
    (k : ℕ) : {x // x ∈ X} :=
  xSel (dual_projected_subgradient_method X g xSel γ lam0 k)

/-- A selection rule and stepsize sequence are admissible for the dual projected subgradient
method when every stepsize is positive and each selected point minimizes the corresponding
Lagrangian over `X`. -/
def dual_projected_subgradient_method_is_admissible
    (X : Set E) (f : E → ℝ) (g : Fin m → E → ℝ)
    (xSel : (Fin m → NNReal) → {x // x ∈ X}) (γ : ℕ → ℝ) : Prop :=
  (∀ k : ℕ, 0 < γ k) ∧
    ∀ lam : Fin m → NNReal,
      IsMinOn (fun x ↦ f x + ∑ i, (lam i : ℝ) * g i x) X (xSel lam : E)

section

variable (X : Set E) (g : Fin m → E → ℝ)
variable (xSel : (Fin m → NNReal) → {x // x ∈ X}) (γ : ℕ → ℝ) (lam0 : Fin m → NNReal)

-- Proof sketch: unfold the recursive definition of `dual_projected_subgradient_method` at `0`.
/-- The dual projected-subgradient multiplier sequence starts at the prescribed initial multiplier.
-/
@[simp] theorem dual_projected_subgradient_method_zero :
    (dual_projected_subgradient_method X g xSel γ lam0 (0)) = lam0 := by
  -- The recursive definition returns the initial multiplier at the base index.
  rfl

-- Proof sketch: unfold `dual_projected_subgradient_primal_iterate`; by definition `x^k` is
-- obtained by applying the selection rule `xSel` to the current multiplier iterate `λ^k`.
/-- The primal iterate `x^k` is obtained by applying the supplied selection rule to `λ^k`. -/
@[simp] theorem dual_projected_subgradient_primal_iterate_eq (k : ℕ) :
    (dual_projected_subgradient_primal_iterate X g xSel γ lam0 (k)) = xSel (dual_projected_subgradient_method X g xSel γ lam0 (k)) := by
  -- By definition, the primal iterate is selected from the current multiplier iterate.
  rfl

-- Proof sketch: unfold the recursive clause of `dual_projected_subgradient_method` at `k + 1`
-- and simplify the `if` using the assumption that the current constraint vector vanishes.
/-- If the current constraint vector is zero, the multiplier iterate does not move. -/
theorem dual_projected_subgradient_method_succ_of_constraint_vector_eq_zero
    (k : ℕ)
    (hk : dual_constraint_vector g ((dual_projected_subgradient_primal_iterate X g xSel γ lam0 (k)) : E) = 0) :
    (dual_projected_subgradient_method X g xSel γ lam0 (k + 1)) = (dual_projected_subgradient_method X g xSel γ lam0 (k)) := by
  -- Rewrite the zero-constraint hypothesis in terms of the selected point `xSel (dual_projected_subgradient_method X g xSel γ lam0 (k))`.
  have hk' : dual_constraint_vector g ((xSel (dual_projected_subgradient_method X g xSel γ lam0 (k)) : {x // x ∈ X}) : E) = 0 := by
    simpa [dual_projected_subgradient_primal_iterate] using hk
  -- Unfold one recursion step and simplify the zero branch of the update rule.
  simp [dual_projected_subgradient_method, hk']

-- Proof sketch: unfold the recursive clause of `dual_projected_subgradient_method` at `k + 1`
-- and simplify the `if` using the assumption that the current constraint vector is nonzero.
/-- If the current constraint vector is nonzero, the next multiplier iterate is the normalized
positive-part update. -/
theorem dual_projected_subgradient_method_succ_of_constraint_vector_ne_zero
    (k : ℕ)
    (hk : dual_constraint_vector g ((dual_projected_subgradient_primal_iterate X g xSel γ lam0 (k)) : E) ≠ 0) :
    (dual_projected_subgradient_method X g xSel γ lam0 (k + 1)) =
      dual_projected_subgradient_multiplier_update g (γ k) (dual_projected_subgradient_method X g xSel γ lam0 (k)) (dual_projected_subgradient_primal_iterate X g xSel γ lam0 (k)) := by
  -- Rewrite the nonzero-constraint hypothesis in terms of the selected point `xSel (dual_projected_subgradient_method X g xSel γ lam0 (k))`.
  have hk' : dual_constraint_vector g ((xSel (dual_projected_subgradient_method X g xSel γ lam0 (k)) : {x // x ∈ X}) : E) ≠ 0 := by
    simpa [dual_projected_subgradient_primal_iterate] using hk
  -- Unfold one recursion step and simplify the nonzero branch of the update rule.
  simp [dual_projected_subgradient_method, dual_projected_subgradient_primal_iterate, hk']

-- Proof sketch: unfold `dual_projected_subgradient_method_is_admissible` and read off the
-- positivity component.
/-- Under the admissibility condition, every stepsize in the dual projected subgradient method is
strictly positive. -/
theorem dual_projected_subgradient_method_stepsize_pos
    {f : E → ℝ}
    (h : dual_projected_subgradient_method_is_admissible X f g xSel γ)
    (k : ℕ) :
    0 < γ k := by
  -- The first component of admissibility is positivity of every stepsize.
  exact h.1 k

-- Proof sketch: unfold `dual_projected_subgradient_method_is_admissible`; the minimizer clause
-- applied to the current multiplier `λ^k` gives exactly the displayed `IsMinOn` statement.
/-- Under the admissibility condition, the selected primal iterate `x^k` minimizes the
Lagrangian over `X` at the current multiplier `λ^k`. -/
theorem dual_projected_subgradient_primal_iterate_isMinOn
    {f : E → ℝ}
    (h : dual_projected_subgradient_method_is_admissible X f g xSel γ)
    (k : ℕ) :
    IsMinOn (fun x ↦ f x + ∑ i, ((dual_projected_subgradient_method X g xSel γ lam0 (k)) i : ℝ) * g i x) X ((dual_projected_subgradient_primal_iterate X g xSel γ lam0 (k)) : E) := by
  -- Apply the minimizer clause of admissibility at the current multiplier iterate.
  simpa [dual_projected_subgradient_primal_iterate] using h.2 (dual_projected_subgradient_method X g xSel γ lam0 (k))

end

end
