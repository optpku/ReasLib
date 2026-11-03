/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
import ReasLib.AlgebraicGeometry.Scheme.Gluing.Picard

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopCat TopologicalSpace
open TopCat.Sheaf
open scoped AlgebraicGeometry

noncomputable section

universe u

/- Lemma 53.15.5 (1): glueing two points gives an exact sequence
`Additive kˣ ⟶ X.left.PicardGroup ⟶ X'.left.PicardGroup ⟶ 0`. -/

/- Lemma 53.15.5 (2): when the glued points lie in different connected components,
the exact Picard sequence can be chosen with zero first map. -/

/- Lemma 53.15.5 (3): when `X'` is proper and the glued points lie in the same
connected component, the exact Picard sequence can be chosen with injective first map. -/

