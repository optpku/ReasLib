/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Coherent
public import ReasLib.CategoryTheory.DerivedCategory.CohomologyIn.ToUnbounded
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.InternalHom.Basic
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.QuasiCompact
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Coherent.Category
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.Dualizing.Basic

/-!
# Duality for dualizing complexes on algebraic spaces

Derived internal Hom into a dualizing complex on a locally Noetherian algebraic space
restricts to an anti-equivalence of complexes with coherent cohomology, equipped with the
canonical bidual isomorphism. On a quasi-compact algebraic space it exchanges bounded-below
and bounded-above coherent complexes and restricts to bounded coherent complexes.
-/

@[expose] public section
open CategoryTheory
open CategoryTheory.ObjectProperty
open AlgebraicGeometry
open AlgebraicGeometry.AlgebraicSpace
open DerivedCategory.TStructure
open scoped DerivedCategory.CohomologyIn
noncomputable section
universe u
namespace AlgebraicGeometry.AlgebraicSpace.DerivedQCoh.IsDualizingComplex
variable {S : Scheme.{u}} {X : AlgebraicSpace S} [IsLocallyNoetherian X]

section PlusDuality
variable [IsQuasiCompact X]
open DerivedCategory.Plus.CohomologyIn

end PlusDuality

section BoundedDuality
variable [IsQuasiCompact X]
open DerivedCategory.Bounded.CohomologyIn

end BoundedDuality
end AlgebraicGeometry.AlgebraicSpace.DerivedQCoh.IsDualizingComplex
