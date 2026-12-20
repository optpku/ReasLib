/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Logic.Function.Iterate
public import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Newton iteration for nonlinear systems

On a finite-dimensional real normed space, the Newton step for `F(x) = 0`
subtracts the inverse Jacobian applied to `F(x)` at a point where the
Jacobian is nonsingular. The trajectory interface records admissibility
at every iterate and supports restarting from any iterate. If a Newton
step preserves admissibility, iterating the step defines a canonical orbit.
In one dimension the update reduces to subtracting the function value
divided by its derivative.

## References

* Yurii Nesterov, *Lectures on Convex Optimization*, 2nd ed. (2018), Chapter 1
-/

public section

open ContinuousLinearMap

noncomputable section

universe u

section System

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

namespace NewtonSystem

/-- Points where the Jacobian of `F` is nonsingular. -/
abbrev AdmissiblePoint (F : E → E) :=
  {x : E // (fderiv ℝ F x).det ≠ 0}

/-- The Newton update at an admissible point. -/
@[expose] def step (F : E → E) (x : AdmissiblePoint F) : E :=
  (x : E) - (((fderiv ℝ F (x : E)).toContinuousLinearEquivOfDetNeZero x.property).symm (F x))

/-- Expanding `step F x` recovers the inverse-Jacobian correction
`x₊ = x - [F'(x)]⁻¹ F(x)`. -/
theorem step_def (F : E → E) (x : AdmissiblePoint F) :
    step F x =
      (x : E) - (((fderiv ℝ F (x : E)).toContinuousLinearEquivOfDetNeZero x.property).symm
        (F x)) :=
  rfl

/-- At an admissible point `p`, the Newton displacement solves the linearized equation
`F'(p) (step F p - p) = -F(p)`. -/
theorem step_linearization (F : E → E) (p : AdmissiblePoint F) :
    (fderiv ℝ F (p : E)) (step F p - (p : E)) = -F p := by
  rw [step_def, sub_right_comm, sub_self, zero_sub, map_neg]
  congr 1
  rw [← toContinuousLinearEquivOfDetNeZero_apply _ p.property]
  exact ContinuousLinearEquiv.apply_symm_apply _ _

/-- The admissible Newton domain is preserved by taking one Newton step. This is the extra
well-definedness hypothesis needed to build the canonical recursive orbit. -/
@[expose] def StepPreservesAdmissibility (F : E → E) : Prop :=
  ∀ x : AdmissiblePoint F, (fderiv ℝ F (step F x)).det ≠ 0

/-- The Newton step as an endomap of the admissible domain under preservation of admissibility. -/
private def stepMap (F : E → E) (hstep : StepPreservesAdmissibility F) :
    AdmissiblePoint F → AdmissiblePoint F :=
  fun x ↦ ⟨step F x, hstep x⟩

/-- A Newton method for the system `F(x) = 0` starting at `x0` is a trajectory whose
zeroth value is `x0` and whose successors are given by the Newton update. The Jacobian
is nonsingular at every iterate, so each correction along the trajectory is well defined. -/
abbrev Method (F : E → E) (x0 : E) :=
  {u : ℕ → E // u 0 = x0 ∧
    (∀ k, (fderiv ℝ F (u k)).det ≠ 0) ∧
      ∀ (k : ℕ) (hk : (fderiv ℝ F (u k)).det ≠ 0),
        u (k + 1) = step F ⟨u k, hk⟩}

namespace Method

/-- The underlying trajectory of a Newton method, valued in the ambient space. -/
@[expose] def iterates {F : E → E} {x0 : E} (method : Method F x0) : ℕ → E :=
  method.val

/-- The Jacobian of `F` is nonsingular at every iterate of a Newton method. -/
theorem jacobian_nondegenerate
    {F : E → E} {x0 : E} (method : Method F x0) (k : ℕ) :
    (fderiv ℝ F (method.iterates k)).det ≠ 0 :=
  method.property.2.1 k

/-- The Newton iterates, valued in the natural admissible domain. -/
@[expose] def x {F : E → E} {x0 : E} (method : Method F x0) (k : ℕ) :
    AdmissiblePoint F :=
  ⟨method.iterates k, method.jacobian_nondegenerate k⟩

/-- The zeroth admissible iterate has ambient value `x0`. -/
theorem x_zero {F : E → E} {x0 : E} (method : Method F x0) :
    (method.x 0 : E) = x0 :=
  method.property.1

/-- The ambient value of each successor is the Newton update at the previous admissible point. -/
theorem step_eq {F : E → E} {x0 : E} (method : Method F x0) (k : ℕ) :
    (method.x (k + 1) : E) = step F (method.x k) :=
  method.property.2.2 k (method.jacobian_nondegenerate k)

/-- Construct a Newton method from a trajectory of admissible points starting at `x0`
and satisfying the Newton recurrence. -/
@[expose] def ofPoints {F : E → E} {x0 : E} (x : ℕ → AdmissiblePoint F)
    (x_zero : (x 0 : E) = x0)
    (step_eq : ∀ k : ℕ, (x (k + 1) : E) = step F (x k)) : Method F x0 :=
  ⟨fun k ↦ (x k : E), x_zero, fun k ↦ (x k).property, fun k _ ↦ step_eq k⟩

/-- The ambient iterates of a method constructed from admissible points are their ambient values. -/
@[simp] theorem ofPoints_iterates {F : E → E} {x0 : E} (x : ℕ → AdmissiblePoint F)
    (x_zero : (x 0 : E) = x0)
    (step_eq : ∀ k : ℕ, (x (k + 1) : E) = step F (x k)) (k : ℕ) :
    (ofPoints x x_zero step_eq).iterates k = (x k : E) :=
  rfl

/-- Constructing a Newton method from admissible points recovers the supplied point at each index. -/
@[simp] theorem ofPoints_x {F : E → E} {x0 : E} (x : ℕ → AdmissiblePoint F)
    (x_zero : (x 0 : E) = x0)
    (step_eq : ∀ k : ℕ, (x (k + 1) : E) = step F (x k)) (k : ℕ) :
    (ofPoints x x_zero step_eq).x k = x k :=
  Subtype.ext rfl

/-- Every Newton method starts from its prescribed initial point. -/
@[simp] theorem zero_eq
    {F : E → E} {x0 : E} (method : Method F x0) :
    method.iterates 0 = x0 :=
  method.x_zero

/-- Each iterate of a Newton method is the Newton update of the previous iterate. -/
theorem succ_eq
    {F : E → E} {x0 : E} (method : Method F x0) (k : ℕ) :
    method.iterates (k + 1) = step F (method.x k) :=
  method.step_eq k

/-- The tail of a Newton method started at iterate `k` is again a Newton method, now with initial
point `method.iterates k`. -/
@[expose] def tail {F : E → E} {x0 : E} (method : Method F x0) (k : ℕ) :
    Method F (method.iterates k) :=
  ofPoints (fun j ↦ method.x (j + k))
    (by
      rw [Nat.zero_add]
      rfl)
    (fun j ↦ by
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using method.step_eq (j + k))

/-- Evaluating the Newton tail at index `j` recovers the original orbit at index `j + k`. -/
@[simp] theorem tail_apply
    {F : E → E} {x0 : E} (method : Method F x0) (k j : ℕ) :
    (method.tail k).iterates j = method.iterates (j + k) :=
  rfl

end Method

/-- The canonical recursive Newton orbit on the admissible domain, defined when admissibility is
preserved by one Newton step. -/
@[expose] def orbitPoint (F : E → E) (x0 : AdmissiblePoint F)
    (hstep : StepPreservesAdmissibility F) : ℕ → AdmissiblePoint F :=
  fun k ↦ (fun x : AdmissiblePoint F ↦ (⟨step F x, hstep x⟩ : AdmissiblePoint F))^[k] x0

/-- The underlying trajectory in `E` of the canonical recursive Newton orbit. -/
@[expose] def orbit (F : E → E) (x0 : AdmissiblePoint F)
    (hstep : StepPreservesAdmissibility F) : ℕ → E :=
  fun k ↦ orbitPoint F x0 hstep k

/-- The zeroth point of the canonical Newton orbit is the initial point. -/
@[simp] theorem orbit_zero (F : E → E) (x0 : AdmissiblePoint F)
    (hstep : StepPreservesAdmissibility F) :
    orbit F x0 hstep 0 = x0 :=
  rfl

/-- The Jacobian of `F` is nonsingular at every point of the canonical Newton orbit. -/
theorem orbit_jacobian_nondegenerate (F : E → E) (x0 : AdmissiblePoint F)
    (hstep : StepPreservesAdmissibility F) (k : ℕ) :
    (fderiv ℝ F (orbit F x0 hstep k)).det ≠ 0 :=
  (orbitPoint F x0 hstep k).property

/-- The canonical Newton orbit satisfies the recursive Newton update rule. -/
theorem orbit_succ (F : E → E) (x0 : AdmissiblePoint F)
    (hstep : StepPreservesAdmissibility F) (k : ℕ) :
    orbit F x0 hstep (k + 1) =
      step F (orbitPoint F x0 hstep k) := by
  have hiter :=
    congrArg (fun y : AdmissiblePoint F ↦ (y : E))
      (Function.iterate_succ_apply' (stepMap F hstep) k x0)
  change (((stepMap F hstep)^[k + 1] x0 : AdmissiblePoint F) : E) =
    step F ((stepMap F hstep)^[k] x0)
  exact hiter

end NewtonSystem

end System

/-- For scalar maps, a nonzero derivative makes the Fréchet derivative invertible. -/
theorem fderiv_det_ne_zero_of_deriv_ne_zero {φ : ℝ → ℝ} {t : ℝ}
    (hφ' : deriv φ t ≠ 0) :
    (fderiv ℝ φ t).det ≠ 0 := by
  simpa [det_toSpanSingleton, ← toSpanSingleton_deriv] using hφ'

namespace NewtonSystem

/-- The inverse of a nonzero scalar multiplication map sends `b` to `b / a`. -/
private theorem toSpanSingleton_symm_apply_eq_div (a b : ℝ) (ha : a ≠ 0) :
    ((toSpanSingleton ℝ a).toContinuousLinearEquivOfDetNeZero
      (by simpa [det_toSpanSingleton] using ha)).symm b = b / a := by
  let hdet : (toSpanSingleton ℝ a).det ≠ 0 := by simpa [det_toSpanSingleton] using ha
  let e := (toSpanSingleton ℝ a).toContinuousLinearEquivOfDetNeZero hdet
  change e.symm b = b / a
  apply e.injective
  rw [e.apply_symm_apply]
  change b = (toSpanSingleton ℝ a).toContinuousLinearEquivOfDetNeZero hdet (b / a)
  rw [toContinuousLinearEquivOfDetNeZero_apply, toSpanSingleton_apply, smul_eq_mul,
    div_mul_cancel₀ _ ha]

/-- If `φ'(t) ≠ 0`, then the system Newton step is the scalar Newton update
`t₊ = t - φ(t) / φ'(t)`. -/
theorem step_scalar_def (φ : ℝ → ℝ) (t : ℝ) (hφ' : deriv φ t ≠ 0) :
    step φ ⟨t, fderiv_det_ne_zero_of_deriv_ne_zero hφ'⟩ = t - φ t / deriv φ t := by
  have hinv (A : ℝ →L[ℝ] ℝ) (hA : A = toSpanSingleton ℝ (deriv φ t))
      (hdet : A.det ≠ 0) :
      (A.toContinuousLinearEquivOfDetNeZero hdet).symm (φ t) = φ t / deriv φ t := by
    subst A
    exact toSpanSingleton_symm_apply_eq_div _ _ hφ'
  change t - ((fderiv ℝ φ t).toContinuousLinearEquivOfDetNeZero
    (fderiv_det_ne_zero_of_deriv_ne_zero hφ')).symm (φ t) = t - φ t / deriv φ t
  rw [hinv _ toSpanSingleton_deriv.symm]

end NewtonSystem

end
