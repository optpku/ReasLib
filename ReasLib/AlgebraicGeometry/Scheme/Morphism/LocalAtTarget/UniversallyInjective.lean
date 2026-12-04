/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.LocalAtTarget.AffineDescent
public import Mathlib.AlgebraicGeometry.Morphisms.FlatDescent

/-!
# Descent of universally injective morphisms

This module reexports fpqc descent for universal injectivity, the condition that
the map on points is injective after every base change. The descent result uses
the criterion that the diagonal is surjective. The module also reexports the
affine descent and cover refinement API.
-/

@[expose] public section

universe u

open CategoryTheory

namespace AlgebraicGeometry.UniversallyInjective

end AlgebraicGeometry.UniversallyInjective
