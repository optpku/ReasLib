/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Submersive

/-!
# Flat and submersive morphisms

This module re-exports flatness and submersiveness for scheme morphisms. A submersive
morphism induces a quotient map on the underlying spaces. Universal submersiveness
requires this property after every base change.
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry

end AlgebraicGeometry
