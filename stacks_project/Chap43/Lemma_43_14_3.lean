/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
import ReasLib.AlgebraicGeometry.Scheme.IdealSheafData.IntersectionMultiplicity

@[expose] public section

open CategoryTheory TopologicalSpace
open AlgebraicGeometry
open Scheme.IdealSheafData
open scoped AlgebraicGeometry

universe u

variable {k : Type u} [Field k] [IsAlgClosed k]
  (X : AlgebraicGeometry.SchemeOverField k) [Variety X]
  [Scheme.Regular X.left] (V W : X.left.IdealSheafData)
  [Variety (Over.mk (V.subschemeι ≫ X.hom))]
  [Variety (Over.mk (W.subschemeι ≫ X.hom))]

/- Lemma 43.14.3 (1): a multiplicity-one component of the proper intersection of two
closed subvarieties in a nonsingular variety has intersection multiplicity one. -/

/- Lemma 43.14.3 (2): the left closed subvariety is smooth at the generic point of a
multiplicity-one component of the proper intersection. -/

/- Lemma 43.14.3 (3): the right closed subvariety is smooth at the generic point of a
multiplicity-one component of the proper intersection. -/

