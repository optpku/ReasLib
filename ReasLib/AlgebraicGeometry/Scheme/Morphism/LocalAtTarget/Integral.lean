/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Integral
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.LocalAtTarget.Affine
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.LocalAtTarget.UniversallyClosed

/-!
# Integral morphisms and locality on the target

This module re-exports the affine-cover criterion for integral morphisms.
Over an affine open cover of the target, the inverse images must be affine
and the induced maps on sections must be integral. It also collects the
target-local imports for affine and universally closed morphisms.
-/

@[expose] public section

universe u

open CategoryTheory

namespace AlgebraicGeometry.IsIntegralHom

end AlgebraicGeometry.IsIntegralHom
