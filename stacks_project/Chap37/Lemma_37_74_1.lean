/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.UniversallyOpen.FinitePresentation
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry
open CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry

universe u

/- Lemma 37.74.1 (1): a morphism of schemes is universally open if and only if its base
change along every locally finitely presented morphism is an open map. -/

/- Lemma 37.74.1 (2): a morphism of schemes is universally open if and only if its base
change along every finite-dimensional relative affine-space projection is an open map. -/

