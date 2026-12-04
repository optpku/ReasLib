/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Finiteness.Defs
public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.Algebra.Module.LocalizedModule.AtPrime
public import ReasLib.Algebra.Category.ModuleCat.SupportedOn.ClosedSupport
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleEmbedding
public import ReasLib.RingTheory.Flatness.LocallyFree

/-!
# Finiteness and closed support of modules

This module collects finiteness conditions for modules, including finite local
freeness on standard-open covers, alongside localization at primes and
closed-support constructions. It also re-exports the degree-zero embedding of
modules into the derived category.
-/

@[expose] public section

open CategoryTheory

universe u

namespace CategoryTheory.ModuleCat.SupportedOn

end CategoryTheory.ModuleCat.SupportedOn
