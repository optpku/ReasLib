/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import ReasLib.AlgebraicGeometry.Scheme.Morphism.LocallyOfType
import StacksCheckRecall

open CategoryTheory
open scoped AlgebraicGeometry

universe u

/- Lemma 29.14.3: if `f : X ⟶ S` is locally of type `P` and `P` is local, then the
map on sections induced by compatible affine opens `U ⊆ X` and `V ⊆ S` has property `P`. -/

