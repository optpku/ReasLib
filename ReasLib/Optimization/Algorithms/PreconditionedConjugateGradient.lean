/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yifan Bai, Wanli Ma, Zichen Wang, Chenyi Li
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Matrix.EuclideanAction
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Preconditioned conjugate gradients

The initialization and update predicates describe preconditioned conjugate gradients
for a linear system with affine residual. They express the preconditioned gradient
using the inverse matrix and recover the equivalent linear solve for a positive-definite
preconditioner.

`PCG.Run` bundles the finite-dimensional matrix recurrence, including the step size and
direction coefficient with their nonzero denominators on continuing steps. Once the
residual vanishes, the run keeps the iterate fixed and the residual and direction zero.

## References

* Curtis R. Vogel, *Computational Methods for Inverse Problems* (2002), Chapter 2.
* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*
  (2006), Chapter 4.
-/

@[expose] public section

namespace PCG

universe u

/-- The initialization clause `f 0 = f0` for the PCG iterate
sequence. -/
abbrev IsInitialized {n : Type u} (f0 : EuclideanSpace ℝ n) (f : ℕ → EuclideanSpace ℝ n) :
    Prop :=
  f 0 = f0

/-- Initialization at `f0` gives `f 0 = f0`. -/
theorem IsInitialized.init_eq {n : Type u} {f0 : EuclideanSpace ℝ n}
    {f : ℕ → EuclideanSpace ℝ n}
    (h : IsInitialized f0 f) :
    f 0 = f0 := by
  -- Unfold the clause abbreviation and read off the stored equality.
  simpa [IsInitialized] using h

/-- The initial gradient clause `g 0 = A.toEuclideanLin (f 0) + b`. -/
abbrev HasInitialGradient {n : Type u} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (b : EuclideanSpace ℝ n)
    (f g : ℕ → EuclideanSpace ℝ n) : Prop :=
  g 0 = A.toEuclideanLin (f 0) + b

/-- The initial gradient is `g 0 = A.toEuclideanLin (f 0) + b`. -/
theorem HasInitialGradient.eq {n : Type u} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} {b : EuclideanSpace ℝ n}
    {f g : ℕ → EuclideanSpace ℝ n}
    (h : HasInitialGradient A b f g) :
    g 0 = A.toEuclideanLin (f 0) + b := by
  -- Unfold the clause abbreviation and recover the displayed initialization formula.
  simpa [HasInitialGradient] using h

/-- The initial preconditioner-application clause
`z 0 = (M⁻¹).toEuclideanLin (g 0)`. -/
abbrev HasInitialPreconditionedGradient {n : Type u} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℝ)
    (g z : ℕ → EuclideanSpace ℝ n) : Prop :=
  z 0 = (M⁻¹).toEuclideanLin (g 0)

/-- The initial preconditioned gradient satisfies
`z 0 = (M⁻¹).toEuclideanLin (g 0)`. -/
theorem HasInitialPreconditionedGradient.eq {n : Type u} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} {g z : ℕ → EuclideanSpace ℝ n}
    (h : HasInitialPreconditionedGradient M g z) :
    z 0 = (M⁻¹).toEuclideanLin (g 0) := by
  -- Unfold the clause abbreviation and recover the displayed inverse-action formula.
  simpa [HasInitialPreconditionedGradient] using h

/-- The initial direction clause `p 0 = -z 0`. -/
abbrev HasInitialDirection {n : Type u} (z p : ℕ → EuclideanSpace ℝ n) : Prop :=
  p 0 = -z 0

/-- The initial search direction is `p 0 = -z 0`. -/
theorem HasInitialDirection.eq {n : Type u}
    {z p : ℕ → EuclideanSpace ℝ n}
    (h : HasInitialDirection z p) :
    p 0 = -z 0 := by
  -- Unfold the clause abbreviation and read off the initial direction update.
  simpa [HasInitialDirection] using h

/-- The initial scalar clause `δ 0 = inner ℝ (g 0) (z 0)`. -/
abbrev HasInitialDelta {n : Type u} [Fintype n]
    (g z : ℕ → EuclideanSpace ℝ n) (δ : ℕ → ℝ) : Prop :=
  δ 0 = inner ℝ (g 0) (z 0)

/-- The initial scalar satisfies `δ 0 = inner ℝ (g 0) (z 0)`. -/
theorem HasInitialDelta.eq {n : Type u} [Fintype n]
    {g z : ℕ → EuclideanSpace ℝ n} {δ : ℕ → ℝ}
    (h : HasInitialDelta g z δ) :
    δ 0 = inner ℝ (g 0) (z 0) := by
  -- Unfold the clause abbreviation and recover the displayed scalar identity.
  simpa [HasInitialDelta] using h

/-- The matrix-action clause `h v = A.toEuclideanLin (p v)`. -/
abbrev HasAppliedDirection {n : Type u} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ)
    (p h : ℕ → EuclideanSpace ℝ n) : Prop :=
  ∀ v : ℕ, h v = A.toEuclideanLin (p v)

/-- At each index `v`, the applied direction is `h v = A.toEuclideanLin (p v)`. -/
theorem HasAppliedDirection.eq {n : Type u} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} {p h : ℕ → EuclideanSpace ℝ n}
    (hh : HasAppliedDirection A p h) (v : ℕ) :
    h v = A.toEuclideanLin (p v) := by
  -- Specialize the pointwise clause at `v`.
  simpa [HasAppliedDirection] using hh v

/-- The step-size clause
`τ v = δ v / inner ℝ (p v) (h v)`. -/
abbrev HasStepSize {n : Type u} [Fintype n] (p h : ℕ → EuclideanSpace ℝ n)
    (δ τ : ℕ → ℝ) : Prop :=
  ∀ v : ℕ, τ v = δ v / inner ℝ (p v) (h v)

/-- At each index `v`, the step size satisfies `τ v = δ v / inner ℝ (p v) (h v)`. -/
theorem HasStepSize.eq {n : Type u} [Fintype n]
    {p h : ℕ → EuclideanSpace ℝ n} {δ τ : ℕ → ℝ}
    (hτ : HasStepSize p h δ τ) (v : ℕ) :
    τ v = δ v / inner ℝ (p v) (h v) := by
  -- Specialize the pointwise clause at `v`.
  simpa [HasStepSize] using hτ v

/-- The solution update `f (v + 1) = f v + τ v • p v`. -/
abbrev HasSolutionUpdate {n : Type u} (f p : ℕ → EuclideanSpace ℝ n)
    (τ : ℕ → ℝ) : Prop :=
  ∀ v : ℕ, f (v + 1) = f v + τ v • p v

/-- At each index `v`, the next iterate satisfies `f (v + 1) = f v + τ v • p v`. -/
theorem HasSolutionUpdate.eq {n : Type u}
    {f p : ℕ → EuclideanSpace ℝ n} {τ : ℕ → ℝ}
    (hf : HasSolutionUpdate f p τ) (v : ℕ) :
    f (v + 1) = f v + τ v • p v := by
  -- Specialize the pointwise clause at `v`.
  simpa [HasSolutionUpdate] using hf v

/-- The gradient update `g (v + 1) = g v + τ v • h v`. -/
abbrev HasGradientUpdate {n : Type u} (g h : ℕ → EuclideanSpace ℝ n)
    (τ : ℕ → ℝ) : Prop :=
  ∀ v : ℕ, g (v + 1) = g v + τ v • h v

/-- At each index `v`, the next gradient satisfies `g (v + 1) = g v + τ v • h v`. -/
theorem HasGradientUpdate.eq {n : Type u}
    {g h : ℕ → EuclideanSpace ℝ n} {τ : ℕ → ℝ}
    (hg : HasGradientUpdate g h τ) (v : ℕ) :
    g (v + 1) = g v + τ v • h v := by
  -- Specialize the pointwise clause at `v`.
  simpa [HasGradientUpdate] using hg v

/-- The preconditioner-application update
`z (v + 1) = (M⁻¹).toEuclideanLin (g (v + 1))`. -/
abbrev HasPreconditionerUpdate {n : Type u} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℝ)
    (g z : ℕ → EuclideanSpace ℝ n) : Prop :=
  ∀ v : ℕ, z (v + 1) = (M⁻¹).toEuclideanLin (g (v + 1))

/-- At each index `v`, applying the inverse preconditioner gives
`z (v + 1) = (M⁻¹).toEuclideanLin (g (v + 1))`. -/
theorem HasPreconditionerUpdate.eq {n : Type u} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} {g z : ℕ → EuclideanSpace ℝ n}
    (hz : HasPreconditionerUpdate M g z) (v : ℕ) :
    z (v + 1) = (M⁻¹).toEuclideanLin (g (v + 1)) := by
  -- Specialize the pointwise clause at `v`.
  simpa [HasPreconditionerUpdate] using hz v

/-- Under positive definiteness of `M`, the inverse-action update
implies the solve-form equality `M.toEuclideanLin (z (v + 1)) = g (v + 1)`. -/
theorem HasPreconditionerUpdate.solve_eq {n : Type u} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} {g z : ℕ → EuclideanSpace ℝ n}
    (hz : HasPreconditionerUpdate M g z) (hM : M.PosDef) (v : ℕ) :
    M.toEuclideanLin (z (v + 1)) = g (v + 1) := by
  have hM_det : IsUnit M.det := M.isUnit_iff_isUnit_det.mp hM.isUnit
  rw [HasPreconditionerUpdate.eq hz v, Matrix.toEuclideanLin_mul_apply,
    Matrix.mul_nonsing_inv M hM_det]
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply]

/-- The scalar recurrence `δ (v + 1) = inner ℝ (g (v + 1)) (z (v + 1))`. -/
abbrev HasDeltaUpdate {n : Type u} [Fintype n] (g z : ℕ → EuclideanSpace ℝ n)
    (δ : ℕ → ℝ) : Prop :=
  ∀ v : ℕ, δ (v + 1) = inner ℝ (g (v + 1)) (z (v + 1))

/-- At each index `v`, the next scalar satisfies
`δ (v + 1) = inner ℝ (g (v + 1)) (z (v + 1))`. -/
theorem HasDeltaUpdate.eq {n : Type u} [Fintype n]
    {g z : ℕ → EuclideanSpace ℝ n} {δ : ℕ → ℝ}
    (hδ : HasDeltaUpdate g z δ) (v : ℕ) :
    δ (v + 1) = inner ℝ (g (v + 1)) (z (v + 1)) := by
  -- Specialize the pointwise clause at `v`.
  simpa [HasDeltaUpdate] using hδ v

/-- The direction recurrence
`p (v + 1) = -z (v + 1) + β v • p v`. -/
abbrev HasDirectionUpdate {n : Type u} (z p : ℕ → EuclideanSpace ℝ n)
    (β : ℕ → ℝ) : Prop :=
  ∀ v : ℕ, p (v + 1) = -z (v + 1) + β v • p v

/-- At each index `v`, the next search direction satisfies
`p (v + 1) = -z (v + 1) + β v • p v`. -/
theorem HasDirectionUpdate.eq {n : Type u}
    {z p : ℕ → EuclideanSpace ℝ n} {β : ℕ → ℝ}
    (hp : HasDirectionUpdate z p β) (v : ℕ) :
    p (v + 1) = -z (v + 1) + β v • p v := by
  -- Specialize the pointwise clause at `v`.
  simpa [HasDirectionUpdate] using hp v

/-- A preconditioned conjugate-gradient run for the linear
system `G.mulVec x + b = 0` with preconditioner `W` and initial point `x0` consists of iterates
`x k`, residuals/gradients `r k`, preconditioned residuals `v k`, search directions `d k`, step
sizes `α k`, and recurrence coefficients `β k`. The initialization is `x 0 = x0`,
`r 0 = G.mulVec x0 + b`, and `d 0 = -v 0`. At every stage, `v k = (W⁻¹).mulVec (r k)`. The step
size, iterate, residual, recurrence coefficient, and next direction satisfy the explicit
preconditioned conjugate-gradient recurrences at each nonterminal stage
`r k ≠ 0`, while a terminating stage propagates the zero residual, zero direction, and stationary
iterate thereafter. The denominator conditions record that the fractions defining `α k` and `β k`
are well-defined on nonterminal steps. The field `preconditioner_isUnit` states that `W` is invertible. -/
structure Run {n : ℕ}
    (G W : Matrix (Fin n) (Fin n) ℝ) (b x0 : Fin n → ℝ) where
  x : ℕ → Fin n → ℝ
  r : ℕ → Fin n → ℝ
  v : ℕ → Fin n → ℝ
  d : ℕ → Fin n → ℝ
  α : ℕ → ℝ
  β : ℕ → ℝ
  preconditioner_isUnit : IsUnit W
  x_zero : x 0 = x0
  residual_zero : r 0 = G.mulVec x0 + b
  preconditionedResidual_eq :
    ∀ k : ℕ,
      v k = (W⁻¹).mulVec (r k)
  direction_zero : d 0 = -v 0
  stepSize_denom_ne_zero :
    ∀ k : ℕ, r k ≠ 0 →
      dotProduct (d k) (G.mulVec (d k)) ≠ 0
  stepSize_eq :
    ∀ k : ℕ, r k ≠ 0 →
      α k = dotProduct (r k) (v k) / dotProduct (d k) (G.mulVec (d k))
  iterate_eq :
    ∀ k : ℕ, r k ≠ 0 →
      x (k + 1) = x k + α k • d k
  residual_eq :
    ∀ k : ℕ, r k ≠ 0 →
      r (k + 1) = r k + α k • G.mulVec (d k)
  beta_denom_ne_zero :
    ∀ k : ℕ, r k ≠ 0 →
      dotProduct (r k) (v k) ≠ 0
  beta_eq :
    ∀ k : ℕ, r k ≠ 0 →
      β k = dotProduct (r (k + 1)) (v (k + 1)) / dotProduct (r k) (v k)
  direction_eq :
    ∀ k : ℕ, r k ≠ 0 →
      d (k + 1) = -v (k + 1) + β k • d k
  residual_stationary :
    ∀ k t : ℕ, r k = 0 → k ≤ t → r t = 0
  direction_zero_of_terminated :
    ∀ k t : ℕ, r k = 0 → k ≤ t → d t = 0
  iterate_stationary :
    ∀ k t : ℕ, r k = 0 → k ≤ t → x t = x k

/-- The sequence of iterates of a preconditioned conjugate-gradient run. -/
def Run.iterates
    {n : ℕ} {G W : Matrix (Fin n) (Fin n) ℝ} {b x0 : Fin n → ℝ}
    (A : Run G W b x0) : ℕ → Fin n → ℝ :=
  A.x

/-- A preconditioned conjugate-gradient method terminates at stage `k` when the current
residual/gradient vanishes. -/
def Run.terminatedAt
    {n : ℕ} {G W : Matrix (Fin n) (Fin n) ℝ} {b x0 : Fin n → ℝ}
    (A : Run G W b x0) (k : ℕ) : Prop :=
  A.r k = 0

/-- The gradient `g k` of the run at stage `k` is the linear-system residual `r k`. -/
def Run.g
    {n : ℕ} {G W : Matrix (Fin n) (Fin n) ℝ} {b x0 : Fin n → ℝ}
    (A : Run G W b x0) (k : ℕ) : Fin n → ℝ :=
  A.r k

/-- Once a preconditioned conjugate-gradient method has terminated, all later stages are also
terminating stages. -/
theorem Run.terminatedAt_mono
    {n : ℕ} {G W : Matrix (Fin n) (Fin n) ℝ} {b x0 : Fin n → ℝ}
    (A : Run G W b x0) {k t : ℕ}
    (hk : A.terminatedAt k) (hkt : k ≤ t) :
    A.terminatedAt t :=
  A.residual_stationary k t hk hkt

/-- After termination, the gradient `g` stays equal to `0` at every later stage. -/
theorem Run.g_eq_zero_of_terminatedAt
    {n : ℕ} {G W : Matrix (Fin n) (Fin n) ℝ} {b x0 : Fin n → ℝ}
    (A : Run G W b x0) {k t : ℕ}
    (hk : A.terminatedAt k) (hkt : k ≤ t) :
    A.g t = 0 :=
  A.residual_stationary k t hk hkt

/-- After termination, all later preconditioned residuals are zero. -/
theorem Run.v_eq_zero_of_terminatedAt
    {n : ℕ} {G W : Matrix (Fin n) (Fin n) ℝ} {b x0 : Fin n → ℝ}
    (A : Run G W b x0) {k t : ℕ}
    (hk : A.terminatedAt k) (hkt : k ≤ t) :
    A.v t = 0 := by
  rw [A.preconditionedResidual_eq t, A.residual_stationary k t hk hkt, Matrix.mulVec_zero]

/-- After termination, all later search directions are zero. -/
theorem Run.d_eq_zero_of_terminatedAt
    {n : ℕ} {G W : Matrix (Fin n) (Fin n) ℝ} {b x0 : Fin n → ℝ}
    (A : Run G W b x0) {k t : ℕ}
    (hk : A.terminatedAt k) (hkt : k ≤ t) :
    A.d t = 0 :=
  A.direction_zero_of_terminated k t hk hkt

/-- After termination, the iterate sequence stays constant. -/
theorem Run.x_eq_of_terminatedAt
    {n : ℕ} {G W : Matrix (Fin n) (Fin n) ℝ} {b x0 : Fin n → ℝ}
    (A : Run G W b x0) {k t : ℕ}
    (hk : A.terminatedAt k) (hkt : k ≤ t) :
    A.x t = A.x k :=
  A.iterate_stationary k t hk hkt

/-- A nonterminal preconditioned conjugate-gradient step carries the well-defined PCG quotients
and the updates for the next iterate, residual, and direction. -/
theorem Run.nonterminalStep
    {n : ℕ} {G W : Matrix (Fin n) (Fin n) ℝ} {b x0 : Fin n → ℝ}
    (A : Run G W b x0) {k : ℕ} (hk : A.r k ≠ 0) :
    dotProduct (A.d k) (G.mulVec (A.d k)) ≠ 0 ∧
      A.α k = dotProduct (A.r k) (A.v k) / dotProduct (A.d k) (G.mulVec (A.d k)) ∧
      A.x (k + 1) = A.x k + A.α k • A.d k ∧
      A.r (k + 1) = A.r k + A.α k • G.mulVec (A.d k) ∧
      dotProduct (A.r k) (A.v k) ≠ 0 ∧
      A.β k = dotProduct (A.r (k + 1)) (A.v (k + 1)) / dotProduct (A.r k) (A.v k) ∧
      A.d (k + 1) = -A.v (k + 1) + A.β k • A.d k := by
  refine ⟨A.stepSize_denom_ne_zero k hk, A.stepSize_eq k hk, A.iterate_eq k hk,
    A.residual_eq k hk, A.beta_denom_ne_zero k hk, A.beta_eq k hk, A.direction_eq k hk⟩


end PCG
