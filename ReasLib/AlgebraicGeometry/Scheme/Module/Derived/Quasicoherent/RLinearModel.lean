/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.DifferentialGraded.Functor.HomComplex.Bimodule
public import ReasLib.Algebra.Homology.CochainComplex.DifferentialGraded.HomComplex.DerivedHom.Over
public import ReasLib.Algebra.Homology.DifferentialGradedModule.Derived.Generator
public import ReasLib.Algebra.Homology.DifferentialGradedModule.Derived.Regular
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.GlobalSections.Linear
public import ReasLib.AlgebraicGeometry.Scheme.GlobalSections
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.Comparison
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.Shift
public import ReasLib.CategoryTheory.DerivedCategory.CohomologyIn.Closure
public import ReasLib.CategoryTheory.Pretriangulated.Functor.TriangulatedStructure
public import ReasLib.CategoryTheory.Pretriangulated.Functor.RLinearEquivalence

/-!
# Relative Differential Graded Models of Derived Quasicoherent Modules

A morphism `X ⟶ Spec R` makes complexes of `𝒪_X`-modules `R`-linear. This file records
the resulting endomorphism differential graded algebras, cross-Hom bimodules, and explicit
generator-model data.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.DerivedQCoh.RLinearModel

variable {R : Type u} [CommRing R] {X : Scheme.{u}}

variable (f : X ⟶ Spec (CommRingCat.of R))
variable (K : CochainComplex X.toRingedSpace.Modules ℤ) [K.IsKInjective]

namespace GeneratorModel

end GeneratorModel

end AlgebraicGeometry.Scheme.DerivedQCoh.RLinearModel
