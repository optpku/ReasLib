/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Hilbert.Functor
public import ReasLib.AlgebraicGeometry.Scheme.Limit.Preservation
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FinitePresentation

/-!
# The Hilbert functor and directed affine limits

This module re-exports the Hilbert functor of finite locally free closed subschemes of
fixed rank. It also exports the condition that a set-valued presheaf sends directed
inverse limits of affine schemes to colimits of sets, together with the finite
presentation API for scheme morphisms.
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Hilbert

end AlgebraicGeometry.Hilbert
