/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.Dualizing.Intrinsic
public import ReasLib.Algebra.Homology.DerivedCategory.LocalCohomology.Depth
public import ReasLib.Algebra.Category.ModuleCat.SupportedOn.ClosedSupport
public import ReasLib.RingTheory.Ideal.Localization
public import ReasLib.Algebra.Homology.DerivedCategory.ScalarExtension.CoherentLocalization
public import Mathlib.Order.WithBotTop
public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.RingTheory.Localization.Submodule

/-!
# Derived support, depth, and localization imports

This module re-exports dualizing complexes, depth defined by vanishing of local
cohomology, and the category of closed subsets of a prescribed support. It also
gathers localization imports for ideals, submodules, and derived categories,
together with the basic theory of Krull dimension and orders with adjoined bounds.
-/

@[expose] public section

open CategoryTheory
open DerivedCategory.Plus
open CategoryTheory.DerivedCategory.LocalizationAtPrime
open scoped DerivedCategory.CohomologyIn

noncomputable section

universe u

namespace CategoryTheory.ModuleCat.SupportedOn

end CategoryTheory.ModuleCat.SupportedOn
