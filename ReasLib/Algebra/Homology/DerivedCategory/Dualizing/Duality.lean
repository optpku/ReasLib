/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.Dualizing
public import ReasLib.Algebra.Homology.DerivedCategory.InternalHom.Model.RHom.Cohomology.Noetherian
public import ReasLib.CategoryTheory.DerivedCategory.CohomologyIn.ToUnbounded
public import ReasLib.CategoryTheory.Monoidal.RightInternalHom.Bidual
public import Mathlib.Algebra.Category.FGModuleCat.Basic

/-!
# Duality with a dualizing complex

This module brings together dualizing complexes and derived Hom cohomology over Noetherian
rings. It re-exports the inclusions from bounded variants of the derived category into the
unbounded derived category with the same cohomology condition, as well as the canonical
map from an object to its double dual for a right internal Hom.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.ObjectProperty
open DerivedCategory.TStructure
open scoped DerivedCategory.CohomologyIn

noncomputable section

universe u

namespace CategoryTheory.DerivedCategory.IsDualizingComplex

variable {A : Type u} [CommRing A] [IsNoetherianRing A]
variable [MonoidalCategory (DerivedCategory (ModuleCat.{u} A))]
variable [BraidedCategory (DerivedCategory (ModuleCat.{u} A))]
variable (H : MonoidalClosed (DerivedCategory (ModuleCat.{u} A)))
variable (ω : DerivedCategory (ModuleCat.{u} A)) (hω : ω.IsDualizingComplex H)

include hω

section PlusDuality

open Plus.CohomologyIn

end PlusDuality

section BoundedDuality

open Bounded.CohomologyIn

end BoundedDuality

end CategoryTheory.DerivedCategory.IsDualizingComplex
