/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Ext.Basic
public import Mathlib.Algebra.Homology.LocalCohomology
public import ReasLib.Algebra.Module.IdealPower.Predicate
public import ReasLib.RingTheory.Depth

/-!
# Ideal depth, Ext, and local cohomology

This module re-exports Ext for modules, local cohomology, and depth defined using
regular sequences in an ideal. It also provides the predicates for modules
annihilated by an ideal power and for modules whose elements are individually
annihilated by powers of the ideal.
-/

@[expose] public section

open scoped ENat

universe u

namespace Ideal

variable {A M : Type u} [CommRing A] [IsNoetherianRing A]
  [AddCommGroup M] [Module A M] [Module.Finite A M]

end Ideal
