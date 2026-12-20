/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Calculus.FDeriv.Matrix
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Forward finite-difference Newton iteration

The forward finite-difference Newton recurrence subtracts the inverse
approximate Jacobian applied to the residual, using a prescribed
difference increment at each iterate. The module defines the recursive
orbit and characterizes sequences that follow this update.

It also records when a generated sequence stays in a given set with an
invertible approximate Jacobian at every iterate, and defines the
positive, uniformly bounded increment schedules used in the local theory.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming* (2006), Chapter 3.
-/

public section

noncomputable section

namespace FiniteDifferenceNewton

variable {n : ℕ}

/-- A sequence `x` is generated from `x0` by the forward finite-difference Newton
method with signed steps `hSeq` if it starts at `x0` and each update uses the
inverse of its forward finite-difference Jacobian. -/
@[expose] def Generated
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (x : ℕ → EuclideanSpace ℝ (Fin n))
    (hSeq : ℕ → ℝ) (x0 : EuclideanSpace ℝ (Fin n)) : Prop :=
  x 0 = x0 ∧
    ∀ k : ℕ,
      x (k + 1) =
        x k -
          Matrix.toEuclideanLin
            ((finiteDifferenceJacobianMatrix
              (EuclideanSpace.basisFun (Fin n) ℝ).toBasis (EuclideanSpace.basisFun (Fin n) ℝ).toBasis F (x k) (hSeq k))⁻¹)
            (F (x k))

/-- Generation by forward finite-difference Newton iteration is equivalent to starting
at `x0` and satisfying the update at every index. -/
theorem generated_iff
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (x : ℕ → EuclideanSpace ℝ (Fin n))
    (hSeq : ℕ → ℝ) (x0 : EuclideanSpace ℝ (Fin n)) :
    Generated F x hSeq x0 ↔
      x 0 = x0 ∧
        (∀ k : ℕ,
          x (k + 1) =
            x k -
              Matrix.toEuclideanLin
                ((finiteDifferenceJacobianMatrix
                  (EuclideanSpace.basisFun (Fin n) ℝ).toBasis (EuclideanSpace.basisFun (Fin n) ℝ).toBasis F (x k) (hSeq k))⁻¹)
                (F (x k))) :=
  Iff.rfl

namespace Generated

/-- A generated finite-difference Newton sequence starts at `x0` and satisfies the
finite-difference Newton update at every step. -/
theorem stepSpec
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {x : ℕ → EuclideanSpace ℝ (Fin n)}
    {hSeq : ℕ → ℝ} {x0 : EuclideanSpace ℝ (Fin n)}
    (h : Generated F x hSeq x0) :
    x 0 = x0 ∧
      ∀ k : ℕ,
        x (k + 1) =
          x k -
            Matrix.toEuclideanLin
              ((finiteDifferenceJacobianMatrix
                (EuclideanSpace.basisFun (Fin n) ℝ).toBasis (EuclideanSpace.basisFun (Fin n) ℝ).toBasis F (x k) (hSeq k))⁻¹)
              (F (x k)) :=
  h

/-- The initial point of a generated finite-difference Newton sequence is `x0`. -/
theorem start_eq
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {x : ℕ → EuclideanSpace ℝ (Fin n)}
    {hSeq : ℕ → ℝ} {x0 : EuclideanSpace ℝ (Fin n)}
    (h : Generated F x hSeq x0) :
    x 0 = x0 :=
  h.stepSpec.1

/-- The iterates of a generated finite-difference Newton sequence satisfy the forward finite-difference Newton update. -/
theorem next_eq
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {x : ℕ → EuclideanSpace ℝ (Fin n)}
    {hSeq : ℕ → ℝ} {x0 : EuclideanSpace ℝ (Fin n)}
    (h : Generated F x hSeq x0) (k : ℕ) :
    x (k + 1) =
      x k -
        Matrix.toEuclideanLin
          ((finiteDifferenceJacobianMatrix
            (EuclideanSpace.basisFun (Fin n) ℝ).toBasis (EuclideanSpace.basisFun (Fin n) ℝ).toBasis F (x k) (hSeq k))⁻¹)
          (F (x k)) :=
  h.stepSpec.2 k

end Generated

/-- A forward finite-difference Newton run is well defined on `D` if it follows the
update rule, each iterate and every forward sample belong to `D`, and each stage
Jacobian is a unit. -/
structure WellDefinedOn
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (D : Set (EuclideanSpace ℝ (Fin n))) (x : ℕ → EuclideanSpace ℝ (Fin n))
    (hSeq : ℕ → ℝ) (x0 : EuclideanSpace ℝ (Fin n)) : Prop where
  generated : Generated F x hSeq x0
  mem_domain : ∀ k : ℕ, x k ∈ D
  step_mem_domain : ∀ k : ℕ, ∀ j : Fin n, x k + hSeq k • (EuclideanSpace.basisFun (Fin n) ℝ).toBasis j ∈ D
  jacobian_isUnit :
    ∀ k : ℕ, IsUnit (finiteDifferenceJacobianMatrix
      (EuclideanSpace.basisFun (Fin n) ℝ).toBasis (EuclideanSpace.basisFun (Fin n) ℝ).toBasis F (x k) (hSeq k))

/-- A generated forward finite-difference Newton run is well defined on `D` when
every iterate and forward sample belongs to `D` and each stage Jacobian is a unit. -/
def WellDefinedOn.ofGenerated
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {D : Set (EuclideanSpace ℝ (Fin n))} {x : ℕ → EuclideanSpace ℝ (Fin n)}
    {hSeq : ℕ → ℝ} {x0 : EuclideanSpace ℝ (Fin n)}
    (hGenerated : Generated F x hSeq x0)
    (hMemDomain : ∀ k : ℕ, x k ∈ D)
    (hStepMemDomain : ∀ k : ℕ, ∀ j : Fin n,
      x k + hSeq k • (EuclideanSpace.basisFun (Fin n) ℝ).toBasis j ∈ D)
    (hJacobianUnit : ∀ k : ℕ, IsUnit (finiteDifferenceJacobianMatrix
      (EuclideanSpace.basisFun (Fin n) ℝ).toBasis (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
      F (x k) (hSeq k))) :
    WellDefinedOn F D x hSeq x0 where
  generated := hGenerated
  mem_domain := hMemDomain
  step_mem_domain := hStepMemDomain
  jacobian_isUnit := hJacobianUnit

/-- A run is well defined exactly when it satisfies the update, domain,
forward-sample, and Jacobian unit conditions. -/
theorem wellDefinedOn_iff
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (D : Set (EuclideanSpace ℝ (Fin n)))
    (x : ℕ → EuclideanSpace ℝ (Fin n)) (hSeq : ℕ → ℝ) (x0 : EuclideanSpace ℝ (Fin n)) :
    WellDefinedOn F D x hSeq x0 ↔
      Generated F x hSeq x0 ∧
      (∀ k : ℕ, x k ∈ D) ∧
      (∀ k : ℕ, ∀ j : Fin n, x k + hSeq k • (EuclideanSpace.basisFun (Fin n) ℝ).toBasis j ∈ D) ∧
      ∀ k : ℕ, IsUnit (finiteDifferenceJacobianMatrix
        (EuclideanSpace.basisFun (Fin n) ℝ).toBasis (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
        F (x k) (hSeq k)) :=
  ⟨fun h ↦ ⟨h.generated, h.mem_domain, h.step_mem_domain, h.jacobian_isUnit⟩,
    fun h ↦ WellDefinedOn.ofGenerated h.1 h.2.1 h.2.2.1 h.2.2.2⟩

namespace WellDefinedOn

/-- A well-defined finite-difference Newton sequence records the update rule, domain
membership, forward-step domain membership, and Jacobian invertibility at every step. -/
theorem stepSpec
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {D : Set (EuclideanSpace ℝ (Fin n))} {x : ℕ → EuclideanSpace ℝ (Fin n)}
    {hSeq : ℕ → ℝ} {x0 : EuclideanSpace ℝ (Fin n)}
    (h : WellDefinedOn F D x hSeq x0) :
    Generated F x hSeq x0 ∧
      (∀ k : ℕ, x k ∈ D) ∧
      (∀ k : ℕ, ∀ j : Fin n, x k + hSeq k • (EuclideanSpace.basisFun (Fin n) ℝ).toBasis j ∈ D) ∧
      ∀ k : ℕ, IsUnit (finiteDifferenceJacobianMatrix
        (EuclideanSpace.basisFun (Fin n) ℝ).toBasis (EuclideanSpace.basisFun (Fin n) ℝ).toBasis F (x k) (hSeq k)) :=
  (wellDefinedOn_iff F D x hSeq x0).mp h

/-- A well-defined finite-difference Newton sequence is generated by the finite-difference
Newton update rule. -/
theorem next_eq
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {D : Set (EuclideanSpace ℝ (Fin n))} {x : ℕ → EuclideanSpace ℝ (Fin n)}
    {hSeq : ℕ → ℝ} {x0 : EuclideanSpace ℝ (Fin n)}
    (h : WellDefinedOn F D x hSeq x0) (k : ℕ) :
    x (k + 1) =
      x k -
        Matrix.toEuclideanLin
          ((finiteDifferenceJacobianMatrix
            (EuclideanSpace.basisFun (Fin n) ℝ).toBasis (EuclideanSpace.basisFun (Fin n) ℝ).toBasis F (x k) (hSeq k))⁻¹)
          (F (x k)) :=
  h.generated.next_eq k

end WellDefinedOn

/-- A step sequence is admissible for the finite-difference Newton method with bound `h`
when every step is nonzero and has absolute value at most `h`. -/
@[expose] def AdmissibleSteps (hSeq : ℕ → ℝ) (h : ℝ) : Prop :=
  (∀ k : ℕ, 0 < |hSeq k|) ∧ ∀ k : ℕ, |hSeq k| ≤ h

/-- Admissibility is equivalent to every absolute step lying in `(0, h]`. -/
theorem admissibleSteps_iff (hSeq : ℕ → ℝ) (h : ℝ) :
    AdmissibleSteps hSeq h ↔
      ∀ k : ℕ, 0 < |hSeq k| ∧ |hSeq k| ≤ h := by
  constructor
  · intro hsteps k
    exact ⟨hsteps.1 k, hsteps.2 k⟩
  · intro hsteps
    exact ⟨fun k ↦ (hsteps k).1, fun k ↦ (hsteps k).2⟩

namespace AdmissibleSteps

/-- An admissible finite-difference step sequence has nonzero step size at each stage. -/
theorem pos {hSeq : ℕ → ℝ} {h : ℝ} (hsteps : AdmissibleSteps hSeq h) (k : ℕ) :
    0 < |hSeq k| :=
  hsteps.1 k

/-- An admissible finite-difference step sequence is uniformly bounded by `h`. -/
theorem le {hSeq : ℕ → ℝ} {h : ℝ} (hsteps : AdmissibleSteps hSeq h) (k : ℕ) :
    |hSeq k| ≤ h :=
  hsteps.2 k

end AdmissibleSteps

/-- Forward finite-difference Newton iteration from `x0` with the prescribed signed
steps `hSeq`, defined by primitive recursion with the total matrix inverse. -/
@[expose] def iterates
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (hSeq : ℕ → ℝ) (x0 : EuclideanSpace ℝ (Fin n)) : ℕ → EuclideanSpace ℝ (Fin n)
  | 0 => x0
  | k + 1 =>
      iterates F hSeq x0 k -
        Matrix.toEuclideanLin
          ((finiteDifferenceJacobianMatrix
              (EuclideanSpace.basisFun (Fin n) ℝ).toBasis (EuclideanSpace.basisFun (Fin n) ℝ).toBasis F
              (iterates F hSeq x0 k)
              (hSeq k))⁻¹)
          (F (iterates F hSeq x0 k))

/-- The zeroth forward finite-difference Newton iterate is the initial point. -/
@[simp] theorem iterates_zero
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (hSeq : ℕ → ℝ)
    (x0 : EuclideanSpace ℝ (Fin n)) : iterates F hSeq x0 0 = x0 :=
  rfl

/-- The next forward finite-difference Newton iterate uses the inverse Jacobian at the
current iterate and its prescribed step. -/
theorem iterates_succ
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (hSeq : ℕ → ℝ)
    (x0 : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    iterates F hSeq x0 (k + 1) =
      iterates F hSeq x0 k -
        Matrix.toEuclideanLin
          ((finiteDifferenceJacobianMatrix
            (EuclideanSpace.basisFun (Fin n) ℝ).toBasis (EuclideanSpace.basisFun (Fin n) ℝ).toBasis F
            (iterates F hSeq x0 k) (hSeq k))⁻¹)
          (F (iterates F hSeq x0 k)) :=
  rfl

/-- The recursive forward finite-difference Newton iterates start at `x0` and satisfy
the prescribed update at every step. -/
theorem iterates_generated
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (hSeq : ℕ → ℝ) (x0 : EuclideanSpace ℝ (Fin n)) :
    Generated
      F (iterates F hSeq x0) hSeq x0 := by
  exact ⟨iterates_zero F hSeq x0, iterates_succ F hSeq x0⟩

/-- Every starting point and signed step sequence give a forward finite-difference
Newton run satisfying the recurrence. -/
theorem exists_generated
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (hSeq : ℕ → ℝ) (x0 : EuclideanSpace ℝ (Fin n)) :
    ∃ x : ℕ → EuclideanSpace ℝ (Fin n), Generated F x hSeq x0 := by
  -- Use the primitive-recursive update family as the canonical witness.
  exact ⟨iterates F hSeq x0,
    iterates_generated F hSeq x0⟩

end FiniteDifferenceNewton
