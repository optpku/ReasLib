/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.Algebra.Category.DifferentialGraded.Homotopy
public import ReasLib.Algebra.Homology.CochainComplex.DifferentialGraded
public import ReasLib.CategoryTheory.Functor.Equivalence.QuasiInverse.Composition
public import ReasLib.CategoryTheory.Functor.Equivalence.QuasiInverse.Lift.Diagram
public import ReasLib.CategoryTheory.Functor.Equivalence.Choice
public import ReasLib.CategoryTheory.Functor.Equivalence.IsEquivalence.OfFaithful

/-!
# Enriched cochain homotopy over a linear base ring

Let `C` be an `R`-linear category.  The explicit enrichment
`CochainComplex.differentialGradedCategory C R` has a homotopy category whose morphisms are
closed degree-zero cochains modulo cochain homotopy.  This file compares that category with
Mathlib's ordinary `HomotopyCategory C (ComplexShape.up ℤ)`.

The comparison is parameterized by the linear base ring even though its target is independent
of that choice.  This is useful when an enriched construction is naturally linear over a ring
other than `ℤ`.
-/

@[expose] public section

noncomputable section

universe r u v

open CategoryTheory
open CochainComplex.HomComplex
open DifferentialGradedCategory
open scoped DifferentialGradedCategory

namespace CategoryTheory.CochainComplex.Enriched.Over

variable {R : Type r} [CommRing R]
variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear R C]

/-- Closed degree-zero cochains for the explicit `R`-linear enrichment of cochain complexes. -/
@[stacks 09L7 "closed cochain maps over a linear base ring"]
abbrev ClosedHom (R : Type r) [CommRing R]
    {C : Type u} [Category.{v} C] [Preadditive C] [Linear R C]
    (X Y : CochainComplex C ℤ) :=
  Cocycle X Y 0

/-- Convert a closed cochain in the explicit `R`-linear enrichment to an ordinary morphism of
cochain complexes. -/
@[stacks 09L7 "closed cochain to ordinary cochain map"]
def toHom {X Y : CochainComplex C ℤ} (f : ClosedHom R X Y) : X ⟶ Y :=
  Cocycle.homOf f

/-- Regard an ordinary morphism of cochain complexes as a closed cochain in the explicit
`R`-linear enrichment. -/
@[stacks 09L7 "ordinary cochain map to closed cochain"]
def ofHom {X Y : CochainComplex C ℤ} (f : X ⟶ Y) : ClosedHom R X Y :=
  Cocycle.ofHom f

/-- Ordinary cochain maps and closed cochains in the explicit `R`-linear enrichment are
additively equivalent. -/
@[stacks 09L7 "closed and ordinary cochain map equivalence"]
def compEquiv (X Y : CochainComplex C ℤ) : ClosedHom R X Y ≃+ (X ⟶ Y) :=
  (Cocycle.equivHom X Y).symm

end CategoryTheory.CochainComplex.Enriched.Over
