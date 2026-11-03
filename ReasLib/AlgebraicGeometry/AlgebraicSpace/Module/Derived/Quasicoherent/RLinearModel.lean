/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.HomotopyCategory.KInjective
public import ReasLib.Algebra.Category.DifferentialGraded.Functor.HomComplex.Bimodule
public import ReasLib.Algebra.Category.DifferentialGraded.Representable.Derived
public import ReasLib.Algebra.Homology.CochainComplex.DifferentialGraded
public import ReasLib.Algebra.Homology.CochainComplex.DifferentialGraded.Homotopy.Derived
public import ReasLib.Algebra.Homology.DifferentialGradedModule.Derived.FromModules
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.Basic
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.Perfect
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Linearity
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.QuasiCompact
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Separation.Absolute
public import ReasLib.CategoryTheory.DerivedCategory.CohomologyIn.Closure
public import ReasLib.CategoryTheory.Pretriangulated.Functor.TriangulatedStructure
public import ReasLib.CategoryTheory.Pretriangulated.Generation.Orthogonal

/-!
# Relative differential graded models of derived quasi-coherent modules

A morphism `X ⟶ ofOver (Over.mk (𝟙 (Spec R)))` makes complexes of `𝒪_X`-modules
`R`-linear. This file records the resulting endomorphism differential graded
algebras, cross-Hom bimodules, and canonical derived-Hom functors.
-/

@[expose] public section

open CategoryTheory
open AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.DerivedQCoh.RLinearModel

variable {R : Type u} [CommRing R] {X : AlgebraicSpace (Spec (CommRingCat.of R))}

end AlgebraicGeometry.AlgebraicSpace.DerivedQCoh.RLinearModel
