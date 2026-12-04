/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module
public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.NoncommLocalHom
public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.NoncommIntrinsicDual

/-!
# Local Hom and intrinsic duals for finite ring coefficients

This module re-exports local Hom and the intrinsic étale dual setup for
modules over a finite ring. The local Hom constructions restrict scalars
along a central map from a commutative ring and act on Hom maps by
precomposition with scalar multiplication.
-/

@[expose] public section
open CategoryTheory
open AlgebraicGeometry AlgebraicGeometry.Scheme
noncomputable section
universe u

namespace LocalHomIntrinsicBridge
variable (R : Type (u + 1)) [Ring R] [Finite R]
variable (Y : Scheme.{u})

variable [HasSheafify Y.smallEtaleTopology AddCommGrpCat.{u + 1}]
variable (F : Sheaf Y.smallEtaleTopology (ModuleCat.{u + 1} R))

end LocalHomIntrinsicBridge
