/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Category.Ring.Limits
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.BinaryProducts
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
public import Mathlib.CategoryTheory.Limits.Types.Products
public import ReasLib.Algebra.Category.ModuleCat.LinearLift
public import ReasLib.AlgebraicGeometry.Deformation.SquareZero
public import ReasLib.AlgebraicGeometry.GroupoidsOver.TrivialDeformation

/-!
# Linear Inf and tangent functors of a deformation object

Under condition (RS*), the Type-valued functors `M ↦ Inf(x'_M/x)` and
`M ↦ Lift(x, A[M])` lift uniquely to `A`-linear functors `Inf_x` and `T_x` on
`Mod_A`. Comparison with a first-order thickening `A' ⟶ A` yields an isomorphism
`Inf_x(I) ≅ Inf(x'/x)` and an action of `T_x(I)` on `Lift(x, A')`.
-/

@[expose] public section

-- Public concrete constructions use private implementation declarations.
-- This visibility compatibility option keeps those declarations out of the public API.
set_option backward.privateInPublic true

open CategoryTheory hiding Linear
open AlgebraicGeometry Functor Limits ZeroObject
open AlgebraicGeometry.Deformation
open TrivSqZeroExt
open scoped CategoricalPullback

noncomputable section

universe u

namespace AlgebraicGeometry.GroupoidsOver

variable {S : Scheme.{u}} {X : GroupoidsOver S} 
variable {A : CommRingCat.{u}} {σA : Spec A ⟶ S}

variable {A' : CommRingCat.{u}} {σA' : Spec A' ⟶ S}
variable {fA : A' ⟶ A} {hfA : Spec.map fA ≫ σA' = σA}
variable [hSq : RingHom.IsSquareZeroExtension fA.hom]

/-- The fibre product `A' ×_A A'` of a thickening with itself. -/
private def doubleRing (fA : A' ⟶ A) : CommRingCat.{u} :=
  pullback fA fA

/-- Package a fibre object over `Spec(A')` as a lift of its reindexing along
`Spec(A') ⟶ Spec(A)`. -/
private def liftOfFiber (y : X.p.Fiber (Over.mk σA')) :
    liftCat (Chosen.reindexObj X.p (specOverHom fA hfA) y) fA hfA :=
  @UnderLift.ofHom _ _ _ _ X.p _ _ _
    (Chosen.reindexObj X.p (specOverHom fA hfA) y) _
    (Chosen.cartesianHom X.p (specOverHom fA hfA) y)
    (Chosen.cartesianHom.isHomLift X.p (specOverHom fA hfA) y)

end AlgebraicGeometry.GroupoidsOver
