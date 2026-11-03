/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.Algebra.Category.DifferentialGraded.Functor.HomComplex.Derived
public import ReasLib.Algebra.Homology.CochainComplex.DifferentialGraded.HomComplex.Over
public import ReasLib.Algebra.Homology.CochainComplex.DifferentialGraded.Homotopy.Derived
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat
public import ReasLib.Algebra.Homology.CochainComplex.KInjective.FunctorialResolution
public import ReasLib.CategoryTheory.Functor.Derived.ComputesAt.Total

/-!
# Derived enriched Hom over an explicit base ring

This leaf is the reusable cochain-complex facade for an arbitrary commutative base ring `R`.
The cochain complexes still have integer cohomological grading, while their enriched Hom
objects live in `D(R)`.  Every call to the generic DG construction pins the canonical
`CochainComplex.differentialGradedCategory C R` owner explicitly; this keeps the `R`-linear
enrichment visible without installing a competing global instance.
-/

@[expose] public section

noncomputable section

universe r u v w x

open CategoryTheory
open DifferentialGradedCategory
open scoped DifferentialGradedCategory
open scoped CategoryTheory.CochainComplex.Enriched.Over

namespace CategoryTheory.CochainComplex.Enriched.Over.RHom

variable {R : Type r} [CommRing R]
variable {C : Type u} [Category.{v} C] [Abelian C] [Linear R C]

end CategoryTheory.CochainComplex.Enriched.Over.RHom
