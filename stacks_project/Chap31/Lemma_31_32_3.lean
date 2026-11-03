/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
import ReasLib.AlgebraicGeometry.Scheme.Blowup.BaseChange

open CategoryTheory

universe u

/- Lemma 31.32.3: let `f : X₁ ⟶ X₂` be a flat morphism of schemes. Let `I₂` define a
closed subscheme of `X₂`, and let `I₂.comap f` define its inverse image in `X₁`. If `bᵢ` is
the blowup in the corresponding center for `i = 1, 2`, then there is a morphism between the
blowups making the resulting square cartesian. -/

