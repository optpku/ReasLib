/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module
public import ReasLib.AlgebraicGeometry.Scheme.Module.DeRham.Terms
public import Mathlib.RingTheory.Kaehler.Basic

/-!
# Relative derivation on affine opens

For a scheme `Y` over `Spec A` and an affine open `U` of `Y`,
`sectionDerivation` sends a section of the structure sheaf on `U` to its
relative differential. This additive map is the component on `U` of the
universal sheaf derivation and takes values in sections of the sheaf of
relative one-forms.
-/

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
