/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.LinearAlgebra.SesquilinearForm.Basic
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.CategoryTheory.Monoidal.Closed.Duality
public import ReasLib.RingTheory.Finiteness.Projective

/-!
# Exact pairings of modules

An exact pairing of modules over a commutative ring makes both modules finite projective and
identifies either chosen dual with the corresponding linear dual.  Over a field, the associated
bilinear form is finite-dimensional and nondegenerate.  The API takes the exact pairing explicitly,
so consumers do not need to alter the local instance environment.

@stack 0FNJ
-/

@[expose] public section

universe u

namespace CategoryTheory.ExactPairing

open CategoryTheory.MonoidalCategory
open scoped TensorProduct

section CommRing

variable {R : Type u} [CommRing R]
variable {M N : ModuleCat R}

/-- The closed-monoidal dual of a module is its ordinary linear dual. -/
@[stacks 0FNJ "closed-monoidal dual of a module"]
noncomputable def closedDualIso (M : ModuleCat R) :
    MonoidalClosed.dual M ≅ ModuleCat.of R (Module.Dual R M) :=
  (ModuleCat.homLinearEquiv :
    (M ⟶ 𝟙_ (ModuleCat R)) ≃ₗ[R] Module.Dual R M).toModuleIso

/-- Applying a functional to the first tensor factor of a raw coevaluation element. -/
@[stacks 0FNJ "module dual comparison on elements"]
def fromCoevaluationFn (η : 𝟙_ (ModuleCat R) ⟶ M ⊗ N) (φ : Module.Dual R M) : N :=
  (TensorProduct.lid R N)
    ((TensorProduct.map φ (LinearMap.id : N →ₗ[R] N))
      (η (1 : R)))

/-- Applying a functional to the first tensor factor of an exact-pairing coevaluation. -/
@[stacks 0FNJ "module dual comparison on elements"]
def fromModuleDualFn (p : ExactPairing M N) (phi : Module.Dual R M) : N :=
  fromCoevaluationFn p.coevaluation' phi

/-- A raw evaluation determines a morphism from `N` to `Module.Dual R M`. -/
@[stacks 0FNJ "module morphism induced by evaluation"]
noncomputable def toModuleDualOfEvaluation (ε : N ⊗ M ⟶ 𝟙_ (ModuleCat R)) :
    N ⟶ ModuleCat.of R (Module.Dual R M) :=
  MonoidalClosed.curry ((β_ M N).hom ≫ ε) ≫ (closedDualIso M).hom

/-- The inverse comparison from a chosen left dual `N` to the linear dual of `M`. -/
@[stacks 0FNJ "inverse module dual comparison"]
noncomputable def toModuleDual (p : ExactPairing M N) :
    N ⟶ ModuleCat.of R (Module.Dual R M) :=
  toModuleDualOfEvaluation p.evaluation'

end CommRing

variable {F : Type u} [Field F]
variable {M N : ModuleCat F}

/-- The curried linear evaluation associated to an explicit exact pairing of modules. -/
@[stacks 0FNJ "curried evaluation over a field"]
def evaluationLinear (p : ExactPairing M N) : N →ₗ[F] M →ₗ[F] F :=
  TensorProduct.curry p.evaluation'.hom

end CategoryTheory.ExactPairing
