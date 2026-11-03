/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Presheaf.Sections
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.PullbackStalk
public import ReasLib.AlgebraicGeometry.Scheme.ClosedSubscheme.PointClosure.GenericPoint
public import ReasLib.AlgebraicGeometry.Scheme.Divisor.Dimension
public import ReasLib.AlgebraicGeometry.Scheme.Divisor.OrderOfVanishing.MeromorphicSection
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FiniteType.Immersion
public import ReasLib.RingTheory.LocalRing.TameSymbol.Determinant

/-!
# Prime divisors and reduced point closures

This file records dimension, residue-field, restricted-section, and tame-symbol constructions
for the reduced closure of the generic point of a prime divisor.
-/

@[expose] public section

open CategoryTheory Function Set Topology
open SheafOfModules.RingedSite

noncomputable section

universe u v

namespace AlgebraicGeometry

namespace PrimeDivisor

end PrimeDivisor

namespace Scheme.RegularMeromorphicSectionOrderPresentation

end Scheme.RegularMeromorphicSectionOrderPresentation

namespace PrimeDivisor

end PrimeDivisor

end AlgebraicGeometry
