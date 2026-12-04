/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.LocalAtTarget.AffineDescent
public import Mathlib.AlgebraicGeometry.Morphisms.FlatDescent

/-!
# Universally closed morphisms and descent on the target

This module re-exports affine descent tools and fpqc descent for
universal closedness. To check that a morphism is closed after every base
change, it suffices to verify universal closedness after pulling back
along a faithfully flat, quasi-compact morphism of targets.
-/

@[expose] public section

universe u

open CategoryTheory

namespace AlgebraicGeometry.UniversallyClosed

end AlgebraicGeometry.UniversallyClosed
