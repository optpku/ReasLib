/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.LocalAtTarget.AffineDescent
public import Mathlib.AlgebraicGeometry.Morphisms.FlatDescent

/-!
# Universally open morphisms and descent on the target

This module re-exports affine descent tools and fpqc descent for
universal openness. A morphism is universally open when its underlying
map is open after every base change. This property descends along
faithfully flat, quasi-compact morphisms of targets.
-/

@[expose] public section

universe u

open CategoryTheory

namespace AlgebraicGeometry.UniversallyOpen

end AlgebraicGeometry.UniversallyOpen
