/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module
public import ReasLib.AlgebraicGeometry.Scheme.Module.DeRham.Terms
public import Mathlib.RingTheory.Kaehler.Basic

@[expose] public section
open AlgebraicGeometry CategoryTheory Opposite
universe u
namespace AlgebraicGeometry.Scheme.RelativeDifferentials.Affine

variable {A : Type u} [CommRing A] {Y : Scheme.{u}} (f : Y ⟶ Spec (.of A))
variable (U : Y.affineOpens)

/-- The additive derivation on U is the component of the actual universal
sheaf derivation; no invented coordinate differential is used. -/
noncomputable def sectionDerivation :
    Γ(Y, U.1) →+ Γ(AlgebraicGeometry.Scheme.Modules.DeRham.oneForms f, U.1) :=
  (RingedSpace.Hom.universalDerivation f.toShHom).d (X := op U.1)

end AlgebraicGeometry.Scheme.RelativeDifferentials.Affine
