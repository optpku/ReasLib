/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Ulift
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.Algebra.Homology.CochainComplex.DifferentialGraded.HomComplex.Derived
public import ReasLib.Algebra.Homology.CochainComplex.DifferentialGraded.HomComplex.Derived.Cohomology.Over

/-!
# Integral compatibility facade for enriched Hom cohomology

The reusable owner is
`CategoryTheory.CochainComplex.Enriched.Over.RHom.Cohomology`, parameterized by a commutative
base ring.  This file keeps the historical `R := ℤ` names used by existing consumers without
introducing a second model, localization, or comparison API.
-/

@[expose] public section

noncomputable section

universe u v w g

open CategoryTheory CategoryTheory.Limits DifferentialGradedCategory
open CategoryTheory.CochainComplex.Enriched.Over
open scoped DifferentialGradedCategory

namespace CategoryTheory.CochainComplex.Enriched.RHom.Cohomology

variable {C : Type u} [Category.{v} C] [Abelian C]
variable [HasDerivedCategory.{w} C]

section DerivedHom

end DerivedHom

/-- The historical integral name for the shifted-Hom target. -/
noncomputable abbrev shiftedFunctor (n : ℤ) :
    (DerivedCategory C)ᵒᵖ × DerivedCategory C ⥤ ModuleCat.{max v w} ℤ :=
  Over.RHom.Cohomology.shiftedFunctor (R := ℤ) (C := C) n

section DerivedHomComparison

end DerivedHomComparison

section DerivedHomComparison

end DerivedHomComparison

section Grothendieck

variable [IsGrothendieckAbelian.{g} C]

end Grothendieck

end CategoryTheory.CochainComplex.Enriched.RHom.Cohomology
