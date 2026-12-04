/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Dualizing.Locality
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.InternalHom.Coherent
public import ReasLib.CategoryTheory.Monoidal.RightInternalHom.Bidual

/-!
# Duality for dualizing complexes on schemes

This module brings together the scheme-local framework for dualizing complexes and
coherent cohomology of derived internal Hom. The intended duality functor sends a
complex `E` to the derived internal Hom from `E` to the dualizing complex `K`.
The setup names separate sections for bounded-below and bounded duality on compact,
locally Noetherian schemes.
-/

@[expose] public section
open CategoryTheory
open CategoryTheory.ObjectProperty
open DerivedCategory.TStructure
open scoped DerivedCategory.CohomologyIn
noncomputable section
universe u
namespace AlgebraicGeometry.Scheme.IsDualizingComplex
variable {X : Scheme.{u}} [IsLocallyNoetherian X]
variable [MonoidalCategory (RingedSpace.ModuleDerived X.toRingedSpace)]
variable [BraidedCategory (RingedSpace.ModuleDerived X.toRingedSpace)]
variable (H : MonoidalClosed (RingedSpace.ModuleDerived X.toRingedSpace))
variable (K : RingedSpace.ModuleDerived X.toRingedSpace)

section PlusDuality
variable [CompactSpace X]
open DerivedCategory.Plus.CohomologyIn

end PlusDuality

section BoundedDuality
variable [CompactSpace X]
open DerivedCategory.Bounded.CohomologyIn

end BoundedDuality
end AlgebraicGeometry.Scheme.IsDualizingComplex
