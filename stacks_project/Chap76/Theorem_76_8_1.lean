/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.TopologicalInvariance

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace

universe u

/- Theorem 76.8.1: if `f : X ⟶ Y` is an integral, universally injective, and
surjective morphism of algebraic spaces over a scheme `S`, the functor
`V ↦ V_X = X ×_Y V` defines an equivalence of categories
`Y_spaces,étale ⥤ X_spaces,étale`. -/

