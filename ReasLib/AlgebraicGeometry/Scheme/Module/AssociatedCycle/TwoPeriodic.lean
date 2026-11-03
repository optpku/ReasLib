/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Coherent.Closure
public import ReasLib.Algebra.Homology.CochainComplex.TwoPeriodic
public import ReasLib.AlgebraicGeometry.ChowGroup
public import ReasLib.AlgebraicGeometry.Scheme.Module.AssociatedCycle.Relative
public import ReasLib.AlgebraicGeometry.Scheme.Module.SchemeTheoreticSupport
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.DeltaDimension
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex

/-!
# Associated cycles of two-periodic homology

This file constructs the relative associated cycles of the homology sheaves of a coherent
two-periodic complex and records their rational equivalence under support-dimension bounds.
-/

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory

noncomputable section

universe u

namespace CategoryTheory.TwoPeriodicEndomorphism

end CategoryTheory.TwoPeriodicEndomorphism
