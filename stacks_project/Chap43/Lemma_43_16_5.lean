/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.Scheme.IdealSheafData.IntersectionMultiplicity.CohenMacaulay

@[expose] public section

open CategoryTheory TopologicalSpace
open AlgebraicGeometry
open TopCat.Presheaf
open scoped AlgebraicGeometry

noncomputable section

universe u

/- Lemma 43.16.5: if the local ring of `W` at the generic point of a component of a
proper intersection is Cohen–Macaulay, then its local intersection multiplicity is the
ambient-stalk length of the local ring of `W` modulo a generating regular sequence. -/

