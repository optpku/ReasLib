/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Ulift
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
public import ReasLib.CategoryTheory.Shift.ShiftedHom.Functor

/-!
# Cohomology of explicit-base-ring derived Hom

This leaf gives the generic `R`-linear version of the K-injective Hom-cohomology representation.
It stops at the canonical model and comparison functors; the integral file is only a compatibility
facade for the `R := ℤ` case.
-/

@[expose] public section

noncomputable section

universe r u v w g

open CategoryTheory CategoryTheory.Limits DifferentialGradedCategory
open CategoryTheory.CochainComplex.Enriched.Over
open scoped DifferentialGradedCategory

namespace CategoryTheory.CochainComplex.Enriched.Over.RHom.Cohomology

variable {R : Type r} [CommRing R]
variable {C : Type u} [Category.{v} C] [Abelian C] [Linear R C]
variable [HasDerivedCategory.{w} C]

section DerivedHom

end DerivedHom

/-- Shifted derived Hom on the product of derived objects, lifted to the same module universe. -/
@[stacks 0CS6 "shifted explicit-base-ring derived Hom target"]
noncomputable abbrev shiftedFunctor (n : ℤ) :
    (DerivedCategory.{w} C)ᵒᵖ × DerivedCategory.{w} C ⥤ ModuleCat.{max v w} R :=
  Functor.uncurry.obj (ShiftedHom.linearCoyoneda R (DerivedCategory C) n) ⋙
    ModuleCat.uliftFunctor.{max v w} R

section DerivedHomComparison

end DerivedHomComparison

section ModelNaturality

/-- Associate the two functorial factors without unfolding category presentations. -/
private theorem map_comp_middle_assoc {D E : Type*} [Category D] [Category E]
    (T : D ⥤ E) {A B K : E} {X Y Z : D}
    (a : A ⟶ B) (b : B ⟶ K) (z : K ⟶ T.obj X)
    (d : X ⟶ Y) (e : Y ⟶ Z) :
    (a ≫ b) ≫ z ≫ T.map (d ≫ e) =
      a ≫ (b ≫ z ≫ T.map d) ≫ T.map e := by
  simp only [Functor.map_comp, Category.assoc]

end ModelNaturality

section DerivedHomComparison

end DerivedHomComparison

section Grothendieck

variable [IsGrothendieckAbelian.{g} C]

-- Local instance justification (defeq pin): use the existing total-derived Hom witness for this exact R-linear category.

end Grothendieck

end CategoryTheory.CochainComplex.Enriched.Over.RHom.Cohomology
