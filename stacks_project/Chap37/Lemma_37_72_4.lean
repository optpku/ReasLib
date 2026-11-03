/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.Scheme.HigherDirectImage.StructureSheafSurjectivity

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open AlgebraicGeometry
open scoped AlgebraicGeometry

noncomputable section

universe u

/- Lemma 37.72.4: for a proper morphism with fibers of dimension at most one and
vanishing first cohomology of their structure sheaves, local surjectivity of the
structure-sheaf pushforward map is preserved by every base change. -/

