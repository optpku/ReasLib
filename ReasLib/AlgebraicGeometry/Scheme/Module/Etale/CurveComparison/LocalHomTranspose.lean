/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module
public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.NoncommLocalHomEvaluation
public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.NoncommLocalHomCoefficient

/-!
# Local Hom evaluation and opposite-ring coefficients

This module re-exports the local Hom evaluation and coefficient setups for
module sheaves on the small étale site. It brings together tensor products
over a commutative base ring and scalar restriction along its central maps
to the coefficient ring and its opposite.
-/

@[expose] public section
open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry AlgebraicGeometry.Scheme
noncomputable section
universe u

namespace LocalHomTranspose
variable {A R : Type (u + 1)} [CommRing A] [Ring R]
variable (h : A →+* R) (hc : ∀ (a : A) (r : R), h a * r = r * h a)
variable (Y : Scheme.{u})
variable [Y.smallEtaleTopology.HasSheafCompose (NoncommLocalHom.modules h)]
variable [Y.smallEtaleTopology.HasSheafCompose
  (NoncommLocalHom.modules (NoncommLocalHom.opScalarHom h hc))]
variable [Y.smallEtaleTopology.HasSheafCompose
  (ModuleCat.restrictScalars (RingEquiv.opOp R).toRingHom)]
variable (F : Sheaf Y.smallEtaleTopology (ModuleCat.{u + 1} R))
variable (B : Sheaf Y.smallEtaleTopology (ModuleCat.{u + 1} Rᵐᵒᵖ))
variable (J : Sheaf Y.smallEtaleTopology (ModuleCat.{u + 1} A))

end LocalHomTranspose
