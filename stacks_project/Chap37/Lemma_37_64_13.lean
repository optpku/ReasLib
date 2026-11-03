/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import ReasLib.AlgebraicGeometry.Scheme.Morphism.WeaklyEtale.Cancellation
import StacksCheckRecall

open CategoryTheory

universe u

/- Lemma 37.64.13: a morphism `f : X ⟶ Y` over `S` is weakly étale when the
structure morphisms `f ≫ g : X ⟶ S` and `g : Y ⟶ S` are weakly étale. -/

