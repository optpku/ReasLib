/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.InternalHom.Model.RHom.At
public import ReasLib.CategoryTheory.Monoidal.Closed.PullbackComparison.Natural
public import ReasLib.Algebra.Homology.CochainComplex.DifferentialGraded.HomComplex.Derived.Cohomology.Over
public import ReasLib.CategoryTheory.Shift.ShiftedHom.ModuleCat
import Mathlib.Tactic.CrossRefAttribute

/-!
# Carrier-polymorphic cohomology of canonical `RHom`

This leaf specializes the generic K-injective cohomology owner to `ModuleCat.{v,r} R` while
keeping the carrier universe explicit.  It is the root module-category owner; the shorter
`RHom.Cohomology` facade is its standard same-universe specialization.

@stack 0E1U
-/

@[expose] public section

noncomputable section

universe r v g

open CategoryTheory
open CategoryTheory.CochainComplex.Enriched.Over

namespace CategoryTheory.DerivedCategory.InternalHom.RHom.At.Cohomology

variable {R : Type r} [CommRing R]

/-- 0E1U: The universe-lifted shifted-Hom target for carrier-polymorphic canonical `RHom`. -/
@[stacks 0E1U "carrier-polymorphic shifted-Hom target"]
noncomputable abbrev shiftedFunctor (n : ℤ) :
    (At.Derived.{r, v} (R := R))ᵒᵖ × At.Derived.{r, v} (R := R) ⥤
      ModuleCat.{max (v + 1) r, r} R :=
  CochainComplex.Enriched.Over.RHom.Cohomology.shiftedFunctor
    (R := R) (C := ModuleCat.{v, r} R) n

section Grothendieck

variable [IsGrothendieckAbelian.{g} (ModuleCat.{v, r} R)]

end Grothendieck

end CategoryTheory.DerivedCategory.InternalHom.RHom.At.Cohomology

namespace CategoryTheory.DerivedCategory.InternalHom.RHom.At.BifunctorComparison.Cohomology

variable {R : Type r} [CommRing R]

variable [MonoidalCategory (At.Derived.{r, v} (R := R))]
variable [IsGrothendieckAbelian.{g} (ModuleCat.{v, r} R)]

end CategoryTheory.DerivedCategory.InternalHom.RHom.At.BifunctorComparison.Cohomology
