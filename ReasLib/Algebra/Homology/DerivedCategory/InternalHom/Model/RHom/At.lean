/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.CategoryTheory.Localization.Prod
public import ReasLib.Algebra.Homology.CochainComplex.HomComplex.Comparison
public import ReasLib.Algebra.Homology.CochainComplex.DifferentialGraded.Homotopy.Comparison
public import ReasLib.CategoryTheory.MorphismProperty.SaturatedMultiplicativeSystem
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat
public import ReasLib.Algebra.Homology.CochainComplex.KInjective.FunctorialResolution
public import ReasLib.CategoryTheory.Functor.Derived.ComputesAt.Value.Explicit
import Mathlib.Tactic.CrossRefAttribute

/-!
# Carrier-polymorphic canonical `RHom`

The short module facade in `Model.RHom` is intentionally aligned with the standard same-universe
derived category.  This leaf keeps the carrier universe explicit, so scalar extension and other
cross-universe constructions can use one canonical two-variable owner without changing the legacy
API.

@stack 0E1U
-/

@[expose] public section

noncomputable section

universe r v

open CategoryTheory

namespace CategoryTheory.DerivedCategory.InternalHom.RHom.At

variable {R : Type r} [CommRing R]

/-- `0E1U:` The derived category of `R`-modules with an explicit carrier universe. -/
@[stacks 0E1U "carrier-polymorphic derived module category"]
abbrev Derived :=
  DerivedCategory.{max (v + 1) r, v, max (v + 1) r} (ModuleCat.{v, r} R)

end CategoryTheory.DerivedCategory.InternalHom.RHom.At
