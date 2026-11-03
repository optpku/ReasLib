/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Cohomology.InjectiveHull
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry

noncomputable section

universe u

/- Lemma 58.29.1: for a regular local ring containing a field, an étale quasi-compact
morphism avoiding the closed point and affine over the punctured spectrum has positive-degree
structure-sheaf cohomology isomorphic to a direct sum of copies of an injective hull of the
residue field. -/

