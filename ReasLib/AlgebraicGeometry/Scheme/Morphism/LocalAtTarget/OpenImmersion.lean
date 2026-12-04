/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.LocalAtTarget.AffineDescent
public import Mathlib.AlgebraicGeometry.Morphisms.FlatDescent

/-!
# Open immersions and descent on the target

This module re-exports affine descent tools and fpqc descent for open
immersions. In particular, a morphism is an open immersion if its pullback
along a faithfully flat, quasi-compact morphism of targets is an open
immersion.
-/

@[expose] public section

universe u

open CategoryTheory

namespace AlgebraicGeometry.IsOpenImmersion

end AlgebraicGeometry.IsOpenImmersion
