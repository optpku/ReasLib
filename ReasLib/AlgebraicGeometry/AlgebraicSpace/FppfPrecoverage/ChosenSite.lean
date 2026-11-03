/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Cover.Fppf
public import ReasLib.CategoryTheory.Sites.IndexedSite.CardinalRank
public import Mathlib.CategoryTheory.Sites.Over

/-!
# Chosen big fppf sites of algebraic spaces

A chosen big fppf site retains set-indexed fppf covering families bounded by
both index cardinality and the rank of their complete family codes. Its
presieve presentation generates the fppf topology and can be localized at an
algebraic space.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

namespace ChosenBigFppfSite

variable {S : Scheme.{u}}

end ChosenBigFppfSite

end AlgebraicGeometry.AlgebraicSpace
