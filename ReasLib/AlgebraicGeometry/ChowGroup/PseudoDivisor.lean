/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicCycle.WeilDivisor
public import ReasLib.AlgebraicGeometry.ChowGroup.Gysin
public import ReasLib.AlgebraicGeometry.ChowGroup.Supported
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.PullbackStalk
public import ReasLib.AlgebraicGeometry.Scheme.ClosedSubscheme.PointClosure.GenericPoint
public import ReasLib.AlgebraicGeometry.Scheme.Divisor.Pseudo
public import ReasLib.AlgebraicGeometry.Scheme.Module.Invertible.MeromorphicSection.GenericGerm
public import Mathlib.AlgebraicGeometry.ZariskisMainTheorem

/-!
# Intersection of pseudo-divisors with supported Chow classes

This file defines pseudo-divisor intersection first on cycles and then on Chow classes carrying
an explicit closed support. It also compares the construction for a global section with the
zero-scheme Gysin homomorphism.
-/

@[expose] public section

open CategoryTheory Function Opposite Set Topology
open SheafOfModules.RingedSite

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.PseudoDivisor

end AlgebraicGeometry.Scheme.PseudoDivisor
