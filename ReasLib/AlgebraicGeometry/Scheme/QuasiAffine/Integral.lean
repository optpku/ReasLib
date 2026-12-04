/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Integral
public import Mathlib.AlgebraicGeometry.QuasiAffine

/-!
# Integral morphisms and quasi-affine schemes

This module re-exports Mathlib's quasi-affine scheme API and its theory of
integral morphisms. An integral morphism is affine and induces integral maps
on sections over affine opens of the target. The exports include stability
of integrality under composition and base change.
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme

end AlgebraicGeometry.Scheme
