/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.Restriction
public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.ProjSpec
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.GlobalSections
public import ReasLib.AlgebraicGeometry.Scheme.Module.RingedSpace
public import ReasLib.CategoryTheory.DerivedCategory.Limit.Coproducts

/-!
# Derived global sections and the Proj–Spec diagram

This module re-exports the comparison diagram for a nonnegatively graded ring and its tail
algebra, together with the unbounded right derived functor of module-valued global sections
on ringed spaces. It also brings into scope derived restriction of scalars and coproducts
in derived categories.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

noncomputable section

namespace AlgebraicGeometry

open RingedSpace.Module.Derived Scheme.Hom.AbsoluteProjModel Scheme.Opens

namespace ProjSpec

end ProjSpec
end AlgebraicGeometry
