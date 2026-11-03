/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.Bounded.ExtendNat.Homology
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Cech.Sections
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Bounded.RightDerived.Properties
import Mathlib.Tactic.CrossRefAttribute

/-!
# Cech-to-derived-sections comparisons

A comparison is a single natural transformation in the bounded-below derived category.  Its
ordinary maps in all nonnegative degrees are obtained by applying homology.  Normalization is a
separate proposition: this prevents an arbitrary derived morphism from being mistaken for the
comparison constructed from an injective resolution.
-/

@[expose] public section

open CategoryTheory Opposite TopologicalSpace

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.ModuleCech

variable {X : RingedSpace.{u}} (U : Opens X.carrier)
variable {ι : Type u} (cover : ι → Over U)

namespace Comparison

end Comparison

end AlgebraicGeometry.RingedSpace.ModuleCech

