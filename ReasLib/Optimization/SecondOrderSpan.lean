/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Calculus.Gradient.Hessian
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs

/-!
# Second-order oracle span sequences

At each query point, `secondOrderOracleDirections` takes the closed convex hull
of the solutions of the gradient equation whose operator interpolates between
the Hessian and the identity. An `IsSecondOrderSpanSequence` has genuine gradient
and Hessian data at every query. Each iterate is the initial point plus a vector
in the span of the direction sets at the strictly earlier queries.

## References

* Yurii Nesterov, *Introductory Lectures on Convex Optimization: A Basic Course* (2004), Chapter 4.
-/

@[expose] public section

open scoped Gradient

noncomputable section

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The displayed gradient and Hessian at `x` are genuine first- and second-order oracle data for
`f`. -/
abbrev HasSecondOrderOracleAt (f : E → ℝ) (x : E) : Prop :=
  HasGradientAt f (∇ f x) x ∧ HasFDerivAt (∇ f) (hessian f x) x

/-- The second-order oracle directions at `x` form the closure of the convex hull of the
solutions to `[α I + (1 - α) ∇² f(x)] d = ∇ f(x)` for `α ∈ [0,1]`. -/
def secondOrderOracleDirections
    (f : E → ℝ) (x : E) : Set E :=
  closure (convexHull ℝ (⋃ α : Set.Icc (0 : ℝ) 1, {
    u | (((α : ℝ) • ContinuousLinearMap.id ℝ E + (1 - (α : ℝ)) • hessian f x) u = ∇ f x)
  }))

/- Notation for the second-order oracle-direction set `𝒢_f(x)`. -/
namespace SecondOrderOracleDirections

scoped notation:max "𝒢[" f ";" x "]" => secondOrderOracleDirections f x

end SecondOrderOracleDirections

open scoped SecondOrderOracleDirections

/-- Membership in `𝒢[f; x]` is membership in the closed convex hull of the solution vectors
of the gradient–Hessian equation over `α ∈ [0, 1]`. -/
@[simp] theorem mem_secondOrderOracleDirections
    (f : E → ℝ) (x d : E) :
    d ∈ 𝒢[f; x] ↔
      d ∈ closure (convexHull ℝ (⋃ α : Set.Icc (0 : ℝ) 1, {
        u | (((α : ℝ) • ContinuousLinearMap.id ℝ E + (1 - (α : ℝ)) • hessian f x) u = ∇ f x)
      })) :=
  Iff.rfl

/-- A sequence of test points has genuine second-order oracle data when each query point carries
the displayed gradient and Hessian of `f`. -/
abbrev HasSecondOrderOracleSequence
    (f : E → ℝ) (testPoints : ℕ → E) : Prop :=
  ∀ k : ℕ, HasSecondOrderOracleAt f (testPoints k)

/-- The affine search space generated from the initial point `testPoints 0` and the earlier
second-order oracle directions `𝒢[f; testPoints 0], …, 𝒢[f; testPoints (k - 1)]`. -/
def secondOrderOracleSpanSearchSpace
    (f : E → ℝ) (testPoints : ℕ → E) (k : ℕ) :
    AffineSubspace ℝ E :=
  AffineSubspace.mk' (testPoints 0)
    (Submodule.span ℝ (⋃ i : Fin k, 𝒢[f; testPoints i]))

/-- A second-order span sequence has genuine gradient and Hessian data at every query point.
Each iterate `testPoints k` lies in the translate by `testPoints 0` of the linear span of the
oracle-direction sets from stages strictly before `k`. At stage zero, the affine membership
condition is automatic, and oracle validity still holds at the initial point. -/
def IsSecondOrderSpanSequence
    (f : E → ℝ) (testPoints : ℕ → E) : Prop :=
  HasSecondOrderOracleSequence f testPoints ∧
    ∀ k : ℕ, testPoints k ∈ secondOrderOracleSpanSearchSpace f testPoints k

namespace IsSecondOrderSpanSequence

variable {f : E → ℝ} {testPoints : ℕ → E}

/-- A second-order span sequence queries only points with genuine second-order oracle data. -/
theorem oracle_at
    (hSequence : IsSecondOrderSpanSequence f testPoints) (k : ℕ) :
    HasSecondOrderOracleAt f (testPoints k) :=
  hSequence.1 k

/-- A second-order span sequence keeps every iterate in the corresponding affine search space. -/
theorem span_condition
    (hSequence : IsSecondOrderSpanSequence f testPoints) (k : ℕ) :
    testPoints k ∈ secondOrderOracleSpanSearchSpace f testPoints k :=
  hSequence.2 k

/-- The displacement from the initial point of a second-order span sequence lies in the linear
span of the earlier second-order oracle directions. -/
theorem sub_mem_span
    (hSequence : IsSecondOrderSpanSequence f testPoints) (k : ℕ) :
    testPoints k - testPoints 0 ∈
      Submodule.span ℝ (⋃ i : Fin k, 𝒢[f; testPoints i]) := by
  simpa only [secondOrderOracleSpanSearchSpace, AffineSubspace.mem_mk', vsub_eq_sub] using
    hSequence.span_condition k

end IsSecondOrderSpanSequence

/-- A sequence satisfies the second-order span condition exactly when every query has genuine
oracle data and every displacement from the initial point belongs to the span of the earlier
oracle directions. -/
theorem isSecondOrderSpanSequence_iff
    (f : E → ℝ) (testPoints : ℕ → E) :
    IsSecondOrderSpanSequence f testPoints ↔
      HasSecondOrderOracleSequence f testPoints ∧
        ∀ k : ℕ,
          testPoints k - testPoints 0 ∈
            Submodule.span ℝ (⋃ i : Fin k, 𝒢[f; testPoints i]) := by
  simp only [IsSecondOrderSpanSequence, secondOrderOracleSpanSearchSpace, AffineSubspace.mem_mk',
    vsub_eq_sub]
