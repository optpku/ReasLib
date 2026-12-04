/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Data.List.TFAE
public import ReasLib.Algebra.Module.Injective.ResidueField
public import ReasLib.Algebra.Module.MatlisDuality.InjectiveHullArtinian

/-!
# Imports for Artinian copresentations

This module re-exports the list-based `TFAE` predicate for equivalent
conditions, the residue-field module and dual constructions for local rings,
and the imports for Artinianness of injective hulls in Matlis duality.
-/

@[expose] public section

universe u v w

namespace LinearMap.IsInjectiveHull

end LinearMap.IsInjectiveHull
