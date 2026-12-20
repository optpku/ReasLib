/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.HomComplex.Cohomology
public import ReasLib.Algebra.Homology.CochainComplex.HomComplex.Module
public import ReasLib.Algebra.Homology.HomologicalComplex.PreservesHomology
public import ReasLib.CategoryTheory.Shift.ShiftedHom.ModuleCat
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.CategoryTheory.Linear.Yoneda
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Comparison of module-valued and standard Hom complexes

For an `R`-linear category, the enriched Hom complex is naturally `ModuleCat R`-valued.
Forgetting its scalar action gives Mathlib's standard `AddCommGrpCat`-valued `HomComplex`.
This file owns that chain-level identification, its induced homology comparison, and the
canonical linear equivalence with shifted morphisms in the homotopy category.
@stack 0GWQ
-/

@[expose] public section

noncomputable section

universe w v u

open CategoryTheory ComplexShape HomotopyCategory
open CategoryTheory.CochainComplex

namespace CochainComplex.HomComplex.Module

variable (R : Type w) [CommRing R]
variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear R C]

namespace HomologyHom

/-- The quotient functor's shift comparison as the canonical linear congruence on Hom modules. -/
@[stacks 0A8L "linear quotient-shift comparison"]
noncomputable def quotientShiftLinearEquiv
    (M N : CochainComplex C ℤ) (n : ℤ) :
    ((HomotopyCategory.quotient C (up ℤ)).obj M ⟶
        (HomotopyCategory.quotient C (up ℤ)).obj (N⟦n⟧)) ≃ₗ[R]
      ShiftedHom ((HomotopyCategory.quotient C (up ℤ)).obj M)
        ((HomotopyCategory.quotient C (up ℤ)).obj N) n :=
  CategoryTheory.Linear.homCongr R (Iso.refl _)
    (((HomotopyCategory.quotient C (up ℤ)).commShiftIso n).app N)

/-- Shifted morphisms between the homotopy images of two strict complexes, as a bifunctor. -/
@[stacks 0A8L "shifted homotopy Hom bifunctor on strict complexes"]
noncomputable def shiftedBifunctor (n : ℤ) :
    (CochainComplex C ℤ)ᵒᵖ × CochainComplex C ℤ ⥤ ModuleCat.{v} R :=
  ((HomotopyCategory.quotient C (up ℤ)).op.prod
      (HomotopyCategory.quotient C (up ℤ))) ⋙
    Functor.uncurry.obj
      (ShiftedHom.linearCoyoneda R (HomotopyCategory C (up ℤ)) n)

end HomologyHom

end CochainComplex.HomComplex.Module
