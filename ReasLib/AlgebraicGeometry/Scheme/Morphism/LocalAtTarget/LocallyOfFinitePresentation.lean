/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.LocalAtTarget.AffineDescent
import Mathlib.AlgebraicGeometry.Morphisms.LocalFlatDescent

/-!
# Descent and local finite presentation

This module reexports the affine descent and cover refinement API. It also imports
Mathlib's descent result for local finite presentation along surjective, flat,
quasi-compact morphisms, which uses faithful flat descent for finitely presented
ring maps.
-/

@[expose] public section

universe u

open CategoryTheory

namespace AlgebraicGeometry.LocallyOfFinitePresentation

end AlgebraicGeometry.LocallyOfFinitePresentation
