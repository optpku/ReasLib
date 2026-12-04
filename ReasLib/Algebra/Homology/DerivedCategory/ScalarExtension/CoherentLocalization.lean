/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.ChangeOfRings.Exact
public import ReasLib.Algebra.Category.ModuleCat.FinitePresentation
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat
public import ReasLib.CategoryTheory.DerivedCategory.CohomologyIn.Functor.Exact.Plus
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.RingHom.Flat

/-!
# Scalar extension and localization at a prime

This module re-exports localization of commutative rings at prime ideals and the
change-of-rings results relating flatness to exactness of extension of scalars.
It also exposes finite presentation of modules and the action of exact functors on
bounded-below derived categories with cohomology in a specified object property.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open ExactFunctor.Derived
open DerivedCategory.Plus
open scoped DerivedCategory.CohomologyIn

noncomputable section

universe u

namespace CategoryTheory.DerivedCategory.LocalizationAtPrime

end CategoryTheory.DerivedCategory.LocalizationAtPrime
