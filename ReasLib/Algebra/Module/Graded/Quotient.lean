/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Algebra.DirectSum.Decomposition
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.Tactic.CrossRefAttribute
public import Mathlib.Algebra.GradedMulAction

/-!
# Quotients of internally graded modules

This leaf gives the additive and linear-algebraic core of quotienting an
internally graded module by a homogeneous submodule.  It deliberately depends
only on `DirectSum.Decomposition`: multiplication, a graded algebra, and an
ideal quotient belong in more specialized leaves.
-/

@[expose] public section

open scoped DirectSum

universe u v w

namespace DirectSum.Decomposition

variable {ι : Type u} [DecidableEq ι]
variable {R : Type v} [Ring R]
variable {M : Type w} [AddCommGroup M] [Module R M]

/-
API design: the quotient pieces stay expressed by the canonical Mathlib construction
`(ℳ i).map N.mkQ`.  The family owner below gives that carrier a stable name; the concrete descended
map and its two inverse laws remain separate fine-grained APIs, and `quotientDecomposition`
packages them as reducible class data without registering a global instance depending on a chosen
homogeneity proof.  The descended map is constructed through `Submodule.liftQ`, so its universal
property remains visible to both the statement and its downstream rewrite API.
-/

/-- The componentwise grading on the quotient by a homogeneous submodule.

The quotient is formed over the same scalar ring as the source grading.  A larger-scalar version is
provided by `quotientGradingRestrictScalars` in the restricted-scalars leaf. -/
@[reducible, stacks 052N "quotient grading family"]
def quotientGrading
    (ℳ : ι → Submodule R M) (N : Submodule R M) :
    ι → Submodule R (M ⧸ N) :=
  fun i ↦ (ℳ i).map N.mkQ

/-- The quotient map restricted to one homogeneous component of a module. -/
@[stacks 052N "homogeneous submodule quotient component map"]
def quotientComponentMap
    (ℳ : ι → Submodule R M) (N : Submodule R M) (i : ι) :
    ℳ i →ₗ[R] quotientGrading ℳ N i :=
  LinearMap.codRestrict
    (quotientGrading ℳ N i)
    (N.mkQ.domRestrict (ℳ i))
    (fun x ↦ ⟨x, x.2, rfl⟩)

/-- Decompose a source element and map every component to its corresponding
quotient component. -/
@[stacks 052N "homogeneous submodule quotient predecomposition"]
noncomputable def quotientPredecompose
    (ℳ : ι → Submodule R M) [DirectSum.Decomposition ℳ]
    (N : Submodule R M) :
    M →ₗ[R] DirectSum ι (fun i ↦ quotientGrading ℳ N i) :=
  (DirectSum.lmap fun i ↦ quotientComponentMap ℳ N i).comp
    (DirectSum.decomposeLinearEquiv ℳ).toLinearMap

namespace quotientDecompose

end quotientDecompose

end DirectSum.Decomposition
