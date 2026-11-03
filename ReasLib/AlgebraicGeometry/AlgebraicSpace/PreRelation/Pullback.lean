/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.PreRelation
public import Mathlib.CategoryTheory.Limits.Constructions.Over.Basic

/-!
# Pullback of pre-relations on algebraic spaces

This module defines base change of pre-relations in the slice category of algebraic spaces over a
base algebraic space.
-/

@[expose] public section

open CategoryTheory Limits

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

namespace PreRelation

namespace IsPreEquivalence

end IsPreEquivalence

end PreRelation

end AlgebraicGeometry.AlgebraicSpace
