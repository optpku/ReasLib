/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.AssociatedPoints.Relative.BaseChange
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.ResidueField.Extension
public import ReasLib.RingTheory.KrullDimension.Integral.Zero

/-!
# Relative associated points and algebraic base change

This module collects the base-change context for relative associated points
and the predicates for algebraic and finite extensions of residue fields. It
also re-exports the result that integral extensions preserve Krull dimension
at most zero, so every prime in such an extension of a zero-dimensional ring
is maximal.
-/

@[expose] public section

open CategoryTheory
open AlgebraicGeometry
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Modules.relativeAssassin

end AlgebraicGeometry.Scheme.Modules.relativeAssassin
