/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
import ReasLib.AlgebraicGeometry.Scheme.IdealSheafData.IntersectionMultiplicity.CohenMacaulay

@[expose] public section

open CategoryTheory TopologicalSpace
open AlgebraicGeometry
open TopCat.Presheaf
open scoped AlgebraicGeometry

noncomputable section

universe u

variable {k : Type u} [Field k] (X : SchemeOverField k) [Variety X]
  [Scheme.Regular X.left] (V W : X.left.IdealSheafData)
  [IsIntegral V.subscheme] [IsIntegral W.subscheme]

/- Lemma 43.16.1 (1): at a component where both closed subvarieties are
Cohen–Macaulay, their Serre intersection multiplicity is the local length of the
scheme-theoretic intersection. -/

/- Lemma 43.16.1 (2): if both properly intersecting closed subvarieties are
Cohen–Macaulay, their intersection cycle is the expected-dimensional associated cycle
of their scheme-theoretic intersection. -/

