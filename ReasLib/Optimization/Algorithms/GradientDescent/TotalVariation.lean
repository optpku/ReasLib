/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Algorithms.Initialization
public import ReasLib.Optimization.LineSearch.Profile
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Order.Filter.Extr

/-!
# Steepest descent for discrete total variation

For data `d`, forward matrix `K`, and a regularization matrix depending on the
iterate `x`, the gradient formula is `Kᵀ (K x - d) + α L(x) x`. A run starts
at a prescribed initial guess and subtracts the step size times this gradient.
The exact line-search condition compares the objective at the supplied step
along the negative gradient with its value at every positive trial step.

## References

* Curtis R. Vogel, *Computational Methods for Inverse Problems* (2002), Chapter 8.
-/

public section

open scoped Matrix

universe u v

namespace TVSteepestDescent

/-- The steepest-descent trajectory starts at the initial guess `f0`. -/
abbrev IsInitialized {n : Type u} (f0 : n → ℝ) (f : ℕ → n → ℝ) : Prop :=
  _root_.Optimization.IsInitialized f0 f

/-- Initialization at `f0` is equivalent to the zeroth iterate being `f0`. -/
theorem isInitialized_iff {n : Type u} {f0 : n → ℝ} {f : ℕ → n → ℝ} :
    IsInitialized f0 f ↔ f 0 = f0 := Iff.rfl

/-- An initialized trajectory has zeroth iterate `f0`. -/
theorem IsInitialized.init_eq {n : Type u} {f0 : n → ℝ} {f : ℕ → n → ℝ}
    (h : IsInitialized f0 f) :
    f 0 = f0 := h

/-- The discrete gradient vector `Kᵀ (K f - d) + α • L(f) f` at a current iterate `f`. -/
@[expose] def gradientAt {m : Type u} {n : Type v}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (K : Matrix m n ℝ) (d : m → ℝ) (L : (n → ℝ) → Matrix n n ℝ) (α : ℝ)
    (f : n → ℝ) : n → ℝ :=
  Matrix.mulVec Kᵀ (Matrix.mulVec K f - d) +
    α • Matrix.mulVec (L f) f

/-- The gradient at `f` is the sum of the transposed matrix applied to the residual
and the scaled penalty matrix applied to `f`. -/
theorem gradientAt_eq {m : Type u} {n : Type v}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (K : Matrix m n ℝ) (d : m → ℝ) (L : (n → ℝ) → Matrix n n ℝ) (α : ℝ)
    (f : n → ℝ) :
    gradientAt K d L α f =
      Matrix.mulVec Kᵀ (Matrix.mulVec K f - d) +
        α • Matrix.mulVec (L f) f := rfl

/-- At each index `v`, the supplied gradient vector `g v` equals
`Kᵀ (K f_v - d) + α • L(f_v) f_v`. -/
abbrev HasGradientFormula {m : Type u} {n : Type v}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (K : Matrix m n ℝ) (d : m → ℝ) (L : (n → ℝ) → Matrix n n ℝ) (α : ℝ)
    (f g : ℕ → n → ℝ) : Prop :=
  ∀ v : ℕ, g v = gradientAt K d L α (f v)

/-- The gradient assignment is equivalent to agreement with `gradientAt` at every iterate. -/
theorem hasGradientFormula_iff {m : Type u} {n : Type v}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {K : Matrix m n ℝ} {d : m → ℝ} {L : (n → ℝ) → Matrix n n ℝ} {α : ℝ}
    {f g : ℕ → n → ℝ} :
    HasGradientFormula K d L α f g ↔
      ∀ v : ℕ, g v = gradientAt K d L α (f v) := Iff.rfl

/-- The gradient assignment gives the value of the gradient vector at index `v`. -/
theorem HasGradientFormula.eq {m : Type u} {n : Type v}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {K : Matrix m n ℝ} {d : m → ℝ} {L : (n → ℝ) → Matrix n n ℝ} {α : ℝ}
    {f g : ℕ → n → ℝ}
    (h : HasGradientFormula K d L α f g) (v : ℕ) :
    g v = gradientAt K d L α (f v) := h v

/-- The assigned gradient at index `v` equals the expanded residual and penalty formula. -/
theorem HasGradientFormula.eq_expanded {m : Type u} {n : Type v}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {K : Matrix m n ℝ} {d : m → ℝ} {L : (n → ℝ) → Matrix n n ℝ} {α : ℝ}
    {f g : ℕ → n → ℝ}
    (h : HasGradientFormula K d L α f g) (v : ℕ) :
    g v =
      Matrix.mulVec Kᵀ (Matrix.mulVec K (f v) - d) +
        α • Matrix.mulVec (L (f v)) (f v) := by
  simpa [gradientAt] using h v

/-- At each iterate, the objective at the supplied step along the negative gradient
is at most its value at every strictly positive trial step along that direction. -/
abbrev HasExactLineSearch {n : Type u}
    (T : (n → ℝ) → ℝ) (f g : ℕ → n → ℝ) (τ : ℕ → ℝ) : Prop :=
  ∀ v : ℕ,
    IsMinOn (LineSearch.profile T (f v) (-g v)) (Set.Ioi (0 : ℝ)) (τ v)

/-- Exact line search is equivalent to the objective comparison on the open positive ray
at every iterate. -/
theorem hasExactLineSearch_iff {n : Type u}
    {T : (n → ℝ) → ℝ} {f g : ℕ → n → ℝ} {τ : ℕ → ℝ} :
    HasExactLineSearch T f g τ ↔
      ∀ v : ℕ,
        IsMinOn (LineSearch.profile T (f v) (-g v)) (Set.Ioi (0 : ℝ)) (τ v) := Iff.rfl

/-- At iterate `v`, the objective at the supplied step is at most its value at every
strictly positive trial step along the negative gradient direction. -/
theorem HasExactLineSearch.isMinOn {n : Type u}
    {T : (n → ℝ) → ℝ} {f g : ℕ → n → ℝ} {τ : ℕ → ℝ}
    (h : HasExactLineSearch T f g τ) (v : ℕ) :
    IsMinOn (LineSearch.profile T (f v) (-g v)) (Set.Ioi (0 : ℝ)) (τ v) := h v

/-- The trajectory satisfies the iterate update `f_(v+1) = f_v - τ_v • g_v` at every index. -/
abbrev HasIterateUpdate {n : Type u}
    (f g : ℕ → n → ℝ) (τ : ℕ → ℝ) : Prop :=
  ∀ v : ℕ, f (v + 1) = f v - τ v • g v

/-- The iterate-update condition is equivalent to the successor equation at every index. -/
theorem hasIterateUpdate_iff {n : Type u}
    {f g : ℕ → n → ℝ} {τ : ℕ → ℝ} :
    HasIterateUpdate f g τ ↔
      ∀ v : ℕ, f (v + 1) = f v - τ v • g v := Iff.rfl

/-- The iterate-update condition gives the successor equation at a chosen index `v`. -/
theorem HasIterateUpdate.iterate_eq {n : Type u}
    {f g : ℕ → n → ℝ} {τ : ℕ → ℝ}
    (h : HasIterateUpdate f g τ) (v : ℕ) :
    f (v + 1) = f v - τ v • g v := h v

/-- An initialized trajectory satisfying the gradient assignment and iterate update
has first iterate equal to the initial guess minus the gradient at that guess scaled
by the supplied initial step size. -/
theorem firstIterate_eq {m : Type u} {n : Type v}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {f0 : n → ℝ} {K : Matrix m n ℝ} {d : m → ℝ}
    {L : (n → ℝ) → Matrix n n ℝ} {α : ℝ}
    {f g : ℕ → n → ℝ} {τ : ℕ → ℝ}
    (hinit : IsInitialized f0 f)
    (hgrad : HasGradientFormula K d L α f g)
    (hupdate : HasIterateUpdate f g τ) :
    f 1 = f0 - τ 0 • gradientAt K d L α f0 := by
  -- Start from the iterate-update clause at the initial index.
  rw [hupdate.iterate_eq 0]
  -- First expose the displayed gradient, then rewrite the initial iterate in both places.
  rw [hgrad.eq 0, hinit.init_eq]

/-- A total-variation steepest-descent run starts at `f0`, uses the matrix direction
`Kᵀ (K f_v - d) + α • L(f_v) f_v`, compares the objective `T` at each supplied
step along the negative direction with its values at every positive trial step,
and updates the iterate by `f_(v+1) = f_v - τ_v • g_v`. -/
abbrev IsRun {m : Type u} {n : Type v}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (f0 : n → ℝ) (K : Matrix m n ℝ) (d : m → ℝ)
    (L : (n → ℝ) → Matrix n n ℝ) (α : ℝ) (T : (n → ℝ) → ℝ)
    (f g : ℕ → n → ℝ) (τ : ℕ → ℝ) : Prop :=
  IsInitialized f0 f ∧
    HasGradientFormula K d L α f g ∧
    HasExactLineSearch T f g τ ∧
    HasIterateUpdate f g τ

/-- Initialization, the matrix direction formula, exact line search, and the
successor update together establish that the supplied sequences form a run. -/
theorem IsRun.of_clauses {m : Type u} {n : Type v}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {f0 : n → ℝ} {K : Matrix m n ℝ} {d : m → ℝ}
    {L : (n → ℝ) → Matrix n n ℝ} {α : ℝ} {T : (n → ℝ) → ℝ}
    {f g : ℕ → n → ℝ} {τ : ℕ → ℝ}
    (h_init : TVSteepestDescent.IsInitialized f0 f)
    (h_gradient : TVSteepestDescent.HasGradientFormula K d L α f g)
    (h_lineSearch : TVSteepestDescent.HasExactLineSearch T f g τ)
    (h_update : TVSteepestDescent.HasIterateUpdate f g τ) :
    TVSteepestDescent.IsRun f0 K d L α T f g τ := by
  exact ⟨h_init, h_gradient, h_lineSearch, h_update⟩

end TVSteepestDescent
