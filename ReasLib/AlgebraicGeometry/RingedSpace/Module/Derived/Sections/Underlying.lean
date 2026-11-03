/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Sections
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Sections.Forget
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Composition.BoundedBelow.Exact.Degree
import Mathlib.Tactic.CrossRefAttribute

/-!
# Underlying additive bounded derived sections

This file specializes the exact-second-functor API to sections of module sheaves on an open
subset.  It canonically compares module-valued bounded derived sections, after forgetting the
section-ring action, with the bounded right-derived functor of additive sections.
-/

@[expose] public section

open CategoryTheory TopologicalSpace

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.Module.Derived.Sections

variable {X : RingedSpace.{u}}

end AlgebraicGeometry.RingedSpace.Module.Derived.Sections
