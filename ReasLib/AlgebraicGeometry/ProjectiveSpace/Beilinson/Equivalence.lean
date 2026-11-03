/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.DifferentialGraded.TensorWithObject.Derived.Regular
public import ReasLib.Algebra.Homology.CochainDGAlgebra.DegreeZero.Functor
public import ReasLib.Algebra.Homology.CochainDGAlgebra.Hom.QuasiIso.Derived
public import ReasLib.Algebra.Homology.CochainDGAlgebra.Hom.Restriction.Derived.Adjunction
public import ReasLib.Algebra.Homology.DifferentialGradedModule.Bimodule.TensorProduct.Derived.Unit
public import ReasLib.Algebra.Homology.DifferentialGradedModule.DegreeZero.Triangulated
public import ReasLib.AlgebraicGeometry.ProjectiveSpace.Beilinson.EndomorphismAlgebra
public import ReasLib.AlgebraicGeometry.ProjectiveSpace.Beilinson.Generation
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.Comparison
public import ReasLib.CategoryTheory.DerivedCategory.CohomologyIn.Closure

/-!
# The Beilinson equivalence for projective space

Derived tensoring with the degree-zero Beilinson generator identifies the derived category of
right modules over its graded-matrix endomorphism algebra with the derived category of modules
having quasicoherent cohomology on projective space.
-/

@[expose] public section

open CategoryTheory
open CochainComplex.HomComplex
open SheafOfModules.RingedSite
open SheafOfModules.RingedSite.TensorWithObject
open scoped ModuleCat.Algebra

noncomputable section

universe u

namespace AlgebraicGeometry.ProjectiveSpace.Beilinson

variable (A : Type u) [CommRing A] (n : ℕ)

end AlgebraicGeometry.ProjectiveSpace.Beilinson

end
