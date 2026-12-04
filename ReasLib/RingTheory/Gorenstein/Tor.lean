/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import ReasLib.Algebra.Category.ModuleCat.Tor.Notation
public import ReasLib.Algebra.Module.Injective.Hull
public import ReasLib.RingTheory.Gorenstein.Local

/-!
# Module Tor and injective hulls

This module re-exports notation for the module Tor functors and the definition
of injective hulls as essential embeddings into injective modules. It also
re-exports Gorenstein local rings, residue fields of local rings, and the
basic theory of Krull dimension.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open scoped ModuleTor

universe u

namespace LinearMap.IsInjectiveHull

end LinearMap.IsInjectiveHull
