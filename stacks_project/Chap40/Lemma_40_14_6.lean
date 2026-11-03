/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.GroupoidScheme.AffineOpen.IntegralDescent
import StacksCheckRecall

@[expose] public section

open CategoryTheory
open TopologicalSpace

universe u

/- Lemma 40.14.6: an integral morphism meeting every orbit descends an invariant affine
neighbourhood from the restricted groupoid to the original groupoid. -/

