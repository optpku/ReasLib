/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.FittingIdeal.Flattening
public import ReasLib.AlgebraicGeometry.Scheme.Blowup.ModulePullback

/-!
# Derived modules and blowups for flattening

This module re-exports the tools for studying flattening of modules along
blowups. These include finite local freeness of fixed rank, derived pullback
and its effect on perfectness and Tor amplitude, and the geometry of blowups
and scheme-theoretic closures.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped ModuleRestriction ZeroObject

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Modules

end AlgebraicGeometry.Scheme.Modules
