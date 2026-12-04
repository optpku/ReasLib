/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Gorenstein.Local
public import ReasLib.Algebra.Homology.DerivedCategory.InjectiveAmplitude.Local
public import ReasLib.CategoryTheory.DerivedCategory.InjectiveAmplitude.Single

/-!
# Gorenstein local rings and injective amplitude

This module re-exports the definition of Gorenstein local rings, the local theory
of finite injective dimension involving the residue field, and the derived-category
interface for injective amplitude of objects placed in a single degree.
-/

@[expose] public section

universe u

open CategoryTheory
open scoped DerivedExt

namespace IsGorensteinLocalRing

end IsGorensteinLocalRing
