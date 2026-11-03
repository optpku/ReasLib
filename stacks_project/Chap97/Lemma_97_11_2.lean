/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.RestrictionOfScalars.BaseChange
import StacksCheckRecall

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits
open AlgebraicGeometry.AlgebraicSpace
open AlgebraicGeometry.AlgebraicSpace.RestrictionOfScalars

universe u

/- Lemma 97.11.2: for morphisms `X ⟶ Z ⟶ B` and `B' ⟶ B` of algebraic spaces over a
scheme `S`, with `Z' = B' ×_B Z` and `X' = B' ×_B X`, the fppf sheaves on `Sch/S`
satisfy `Res_{Z'/B'}(X') ≅ B' ×_B Res_{Z/B}(X)`. -/

