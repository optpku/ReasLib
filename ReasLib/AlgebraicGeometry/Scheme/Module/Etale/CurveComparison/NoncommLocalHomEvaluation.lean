/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module
public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.NoncommLocalHom
public import Mathlib.LinearAlgebra.TensorProduct.Basic

/-!
# Inputs for local Hom evaluation

Collects scalar restriction and the precomposition maps on local linear Hom
together with tensor products over a commutative ring. These are the inputs for
evaluating an `A`-linear map on sections of an `R)-module sheaf after restricting
scalars along a central map from `A` to `R`.
-/

@[expose] public section
open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry AlgebraicGeometry.Scheme
noncomputable section
universe u

namespace NoncommLocalHomEvaluation
variable {A R : Type (u + 1)} [CommRing A] [Ring R]
variable (h : A →+* R) (hc : ∀ (a : A) (r : R), h a * r = r * h a)
variable (Y : Scheme.{u})
variable [Y.smallEtaleTopology.HasSheafCompose (NoncommLocalHom.modules h)]
variable (F : Sheaf Y.smallEtaleTopology (ModuleCat.{u + 1} R))
variable (J : Sheaf Y.smallEtaleTopology (ModuleCat.{u + 1} A))

end NoncommLocalHomEvaluation
