/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.SupportedOn.Derived
public import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus
public import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives

/-!
# Modules with support and bounded-below derived functors

This module brings the category of modules supported on a subset of the prime
spectrum together with the machinery for bounded-below right-derived functors.
It also imports the existence of enough injectives in the category of modules.
-/

@[expose] public section

noncomputable section

universe u

namespace CategoryTheory.ModuleCat.SupportedOn

variable {A : Type u} [CommRing A]

end CategoryTheory.ModuleCat.SupportedOn
