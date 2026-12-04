/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Module.Injective.Polynomial
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat
public import ReasLib.CategoryTheory.DerivedCategory.InjectiveAmplitude.Single

/-!
# Injective amplitude and polynomial rings

This module re-exports the derived category of modules and the setting for
injective amplitude of objects viewed as complexes concentrated in one degree.
Its imports also provide injective-dimension theory, change of rings and direct
sums for injective modules, and tensor products with polynomial modules.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u v

