/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.Bounded.ExtendNat
public import ReasLib.Algebra.Homology.DerivedCategory.AddCommGrpCat
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Cech
public import Mathlib.Algebra.Homology.DerivedCategory.Plus
import Mathlib.Tactic.CrossRefAttribute

/-!
# Derived additive Cech complexes of module sheaves

This file owns the basic passage from the additive Cech complex of a module sheaf to the
unbounded derived category.  It is intentionally independent of maps of ringed spaces and of
comparison morphisms.
-/

@[expose] public section

open CategoryTheory TopologicalSpace

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.ModuleCech

end AlgebraicGeometry.RingedSpace.ModuleCech
