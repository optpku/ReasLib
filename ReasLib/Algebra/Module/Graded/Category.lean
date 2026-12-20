/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Algebra.Algebra.Opposite
public import Mathlib.Algebra.Module.Equiv.Opposite
public import Mathlib.Algebra.Module.GradedModule
public import ReasLib.CategoryTheory.Graded.DegreeZero
public import ReasLib.Algebra.Module.Graded.HomogeneousMap
public import Mathlib.Tactic.CrossRefAttribute

/-!
# The graded category of right graded modules

This file packages the standard mathlib presentation of an internally graded algebra, namely a
family `𝒜 : ι → Submodule R A` with a `GradedAlgebra 𝒜` instance.  A right graded module uses the
opposite algebra action, a `DirectSum.Decomposition` of its homogeneous pieces, and
`SetLike.GradedSMul` for compatibility of the action with those pieces.

Morphisms in the ambient graded category are finite sums of homogeneous right-linear maps.  The
ordinary category of graded modules is its degree-zero category.

The short `Right.HomogeneousMap` operations below are reducible typed bridges to the generic
translation owner; this module owns the right-module model and total graded category, not a second
homogeneous-map data representation.
-/

@[expose] public section

noncomputable section

universe x w v u

open CategoryTheory

namespace GradedModule

variable {ι : Type x}
variable {R : Type u} [CommRing R]
variable {A : Type v} [Ring A] [Algebra R A]

/-- The grading on `Aᵐᵒᵖ` obtained from an internal grading on `A`. -/
def oppositeGrading (𝒜 : ι → Submodule R A) : ι → Submodule R Aᵐᵒᵖ :=
  fun i ↦ (𝒜 i).map (MulOpposite.opLinearEquiv R).toLinearMap

variable [DecidableEq ι] [AddCommMonoid ι]

/-- A right graded module over the internally graded algebra `𝒜`.

The mathematical payload is the right `A`-module, its internal direct-sum grading, and the
canonical mathlib `SetLike.GradedSMul` compatibility condition. -/
@[stacks 09MN "right graded modules over an internally graded algebra"]
structure Right (𝒜 : ι → Submodule R A) [GradedAlgebra 𝒜] where
  /-- The underlying type. -/
  carrier : Type w
  /-- The additive group of the underlying module. -/
  [addCommGroup : AddCommGroup carrier]
  /-- The underlying `R`-module. -/
  [moduleBase : Module R carrier]
  /-- The right `A`-module, represented as a left `Aᵐᵒᵖ`-module. -/
  [moduleOpposite : Module Aᵐᵒᵖ carrier]
  /-- Restriction of the right action along `R → Aᵐᵒᵖ` agrees with the `R`-module structure. -/
  [isScalarTower : IsScalarTower R Aᵐᵒᵖ carrier]
  /-- The homogeneous pieces of the module. -/
  grading : ι → Submodule R carrier
  /-- The homogeneous pieces form an internal direct-sum decomposition. -/
  [decomposition : DirectSum.Decomposition grading]
  /-- The right action adds the degree of a homogeneous algebra element. -/
  [gradedSMul : SetLike.GradedSMul (oppositeGrading 𝒜) grading]

namespace Right

variable {𝒜 : ι → Submodule R A} [GradedAlgebra 𝒜]

attribute [instance] Right.addCommGroup Right.moduleBase Right.moduleOpposite
  Right.isScalarTower Right.decomposition Right.gradedSMul

/-- A right graded module coerces to its underlying type. -/
instance instCoeSort : CoeSort (Right (R := R) (A := A) 𝒜) (Type w) where
  coe M := M.carrier

/-- The stored right action of a graded module. -/
def action (M : Right (R := R) (A := A) 𝒜) (x : M) (a : A) : M :=
  MulOpposite.op a • x

/-- A homogeneous right-linear map of degree `n` between right graded modules. -/
@[stacks 09MN "homogeneous maps between right graded modules"]
abbrev HomogeneousMap (L M : Right (R := R) (A := A) 𝒜) (n : ι) :=
  GradedModule.HomogeneousMap Aᵐᵒᵖ L.grading M.grading n

/-- Morphisms in the ambient graded category are finite sums of homogeneous maps. -/
@[stacks 09MN "graded Hom as a direct sum of homogeneous maps"]
abbrev Hom (L M : Right (R := R) (A := A) 𝒜) :=
  DirectSum ι (fun n ↦ HomogeneousMap L M n)

/-- Include one homogeneous component into the total graded Hom module. -/
abbrev Hom.of (L M : Right (R := R) (A := A) 𝒜) (n : ι) :
    HomogeneousMap L M n →ₗ[R] Hom L M :=
  DirectSum.lof R ι (fun i ↦ HomogeneousMap L M i) n

/-- Forget the finite homogeneous decomposition and sum the underlying right-linear maps. -/
def Hom.toLinearMap (L M : Right (R := R) (A := A) 𝒜) :
    Hom L M →ₗ[R] (L →ₗ[Aᵐᵒᵖ] M) :=
  DirectSum.toModule R ι (L →ₗ[Aᵐᵒᵖ] M)
    (fun n ↦ (HomogeneousMap L M n).subtype)

/-- The degree-`n` submodule of the total graded Hom module. -/
def homDegree (L M : Right (R := R) (A := A) 𝒜) (n : ι) : Submodule R (Hom L M) :=
  (Hom.of L M n).range

end Right

end GradedModule
