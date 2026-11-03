/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.BivariantClass.Cospan.ProperPushforward

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

/- Remark 42.33.8 (1): degree-`p` bivariant Chow operations on a cospan
`X ⟶ Z ⟵ Y`, compatible with proper pushforward, flat pullback of fixed
relative dimension, and effective-Cartier Gysin pullback. -/

/- Remark 42.33.8 (2): a proper morphism `f : X₂ ⟶ X₁` defines a degree-zero
bivariant cospan operation on `X₁ ⟶ X₁ ⟵ X₂` by proper pushforward after every
base change. -/

