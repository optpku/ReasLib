/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Tactic.CrossRefAttribute
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import Mathlib.Algebra.Homology.DerivedCategory.Linear
public import Mathlib.CategoryTheory.Functor.Derived.RightDerived
public import Mathlib.CategoryTheory.Localization.Prod
public import ReasLib.Algebra.Category.DifferentialGraded.Functor.HomComplex
public import ReasLib.Algebra.Homology.CochainComplex.DifferentialGraded
public import ReasLib.Algebra.Homology.CochainComplex.HomComplex.Comparison
public import ReasLib.Algebra.Homology.CochainComplex.DifferentialGraded.Homotopy.Comparison
public import Mathlib.Algebra.Homology.DerivedCategory.Fractions
public import ReasLib.CategoryTheory.MorphismProperty.SaturatedMultiplicativeSystem
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat
public import ReasLib.Algebra.Homology.CochainComplex.KInjective.FunctorialResolution
public import ReasLib.CategoryTheory.Functor.Derived.ComputesAt.Value.Explicit
public import ReasLib.Algebra.Homology.CochainComplex.ProjectiveResolution.Basic
public import ReasLib.Algebra.Homology.HomologicalComplex.Termwise.FiniteProjective
public import ReasLib.Algebra.Homology.DerivedCategory.InternalHom.Model.RHom.At.Cohomology
public import ReasLib.Algebra.Homology.DerivedCategory.InternalHom.Model
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.Tensor
public import ReasLib.CategoryTheory.DerivedCategory.Monoidal.Tensor.Right.Closed
public import ReasLib.Algebra.Homology.CochainComplex.DifferentialGraded.HomComplex.Derived.Cohomology.Over
public import ReasLib.CategoryTheory.Shift.ShiftedHom.ModuleCat

/-!
# Cohomology of the canonical module `RHom`

This is the standard same-universe module-category facade for the generic K-injective cohomology
owner.  The generic owner remains carrier-polymorphic; this leaf provides short names for the
usual `ModuleCat.{u} A` presentation and exposes its universe-lifted comparison with shifted
derived morphisms.  No selected closed structure is part of this API.

@stack 0E1U
-/

@[expose] public section

noncomputable section

open CategoryTheory
open CategoryTheory.CochainComplex.Enriched.Over

namespace CategoryTheory.DerivedCategory.InternalHom.RHom

variable {A : Type u} [CommRing A]

namespace Cohomology

/-- 0E1U: The universe-lifted shifted-Hom functor paired with canonical module `RHom` cohomology. -/
@[stacks 0E1U "universe-lifted shifted-Hom target for canonical module RHom"]
noncomputable abbrev shiftedFunctor (n : ℤ) :
    (DerivedCategory (ModuleCat.{u} A))ᵒᵖ × DerivedCategory (ModuleCat.{u} A) ⥤
      ModuleCat.{u + 1} A :=
  CochainComplex.Enriched.Over.RHom.Cohomology.shiftedFunctor
    (R := A) (C := ModuleCat.{u} A) n

section Grothendieck

variable [IsGrothendieckAbelian.{g} (ModuleCat.{u} A)]

end Grothendieck

end Cohomology

end CategoryTheory.DerivedCategory.InternalHom.RHom

/-! The aligned coherent facade is a specialization of the carrier-polymorphic owner above. -/

namespace CategoryTheory.DerivedCategory.InternalHom.RHom.BifunctorComparison.Cohomology

open CategoryTheory
open CategoryTheory.MonoidalClosed

variable {A : Type u} [CommRing A]

variable [MonoidalCategory (DerivedCategory (ModuleCat.{u} A))]
variable [IsGrothendieckAbelian.{g} (ModuleCat.{u} A)]

end CategoryTheory.DerivedCategory.InternalHom.RHom.BifunctorComparison.Cohomology

namespace CategoryTheory.DerivedCategory.InternalHom.RHom.At.Cohomology

open CategoryTheory

variable {A : Type u} [CommRing A]

variable [IsGrothendieckAbelian.{g} (ModuleCat.{u} A)]

end CategoryTheory.DerivedCategory.InternalHom.RHom.At.Cohomology

namespace CategoryTheory.DerivedCategory.InternalHom.RHom.At.BifunctorComparison.Cohomology

universe u g

open CategoryTheory

variable {A : Type u} [CommRing A]

variable [MonoidalCategory (RHom.At.Derived.{u, u} (R := A))]
variable [IsGrothendieckAbelian.{g} (ModuleCat.{u} A)]

end CategoryTheory.DerivedCategory.InternalHom.RHom.At.BifunctorComparison.Cohomology
