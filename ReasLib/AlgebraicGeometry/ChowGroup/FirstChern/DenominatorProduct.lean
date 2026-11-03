/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.ChowGroup.FirstChern
public import ReasLib.AlgebraicGeometry.ChowGroup.WeilDivisor
public import ReasLib.AlgebraicGeometry.Scheme.Module.AssociatedCycle.Relative
public import ReasLib.AlgebraicGeometry.Scheme.Module.Invertible.MeromorphicSection.ComponentRestriction
public import ReasLib.AlgebraicGeometry.Scheme.Module.Invertible.MeromorphicSection.Denominator.Product.Exact
public import ReasLib.RingTheory.LocalRing.DimensionOne.FractionalIdealLength

/-!
# First Chern classes from denominator products

This file forms the multiplicity-weighted sum of componentwise divisors of a
regular meromorphic section and compares it with denominator-product quotient
cycles and first-Chern intersection.
-/

@[expose] public section

open CategoryTheory TopologicalSpace

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Modules.MeromorphicSection

variable {X : Scheme.{u}}

end AlgebraicGeometry.Scheme.Modules.MeromorphicSection

namespace AlgebraicGeometry.Scheme.Modules.DenominatorProduct

open MeromorphicSection

end AlgebraicGeometry.Scheme.Modules.DenominatorProduct
