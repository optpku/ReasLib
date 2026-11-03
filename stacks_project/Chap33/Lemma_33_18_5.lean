/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
import ReasLib.AlgebraicGeometry.Scheme.Morphism.FiniteType.TangentPresentation

open AlgebraicGeometry
open CategoryTheory
open scoped AlgebraicGeometry

universe u

/- Lemma 33.18.5: for a locally finite type morphism, an affine neighborhood of a point has
either an immersion into relative affine space of dimension one greater than the tangent-space
rank or a closed immersion into a smooth scheme of that rank. -/

