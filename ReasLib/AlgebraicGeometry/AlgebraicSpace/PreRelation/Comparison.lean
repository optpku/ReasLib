/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Limits.Constructions.Over.Basic
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.PreRelation.Invariant

/-!
# Comparison square of a pre-relation and a morphism

This module names the comparison morphism `c : U ×_X U ⟶ U ×_B U` of a slice morphism
`φ : U ⟶ X`, the projections `p` and `q` of its pullback along a pre-relation, and the
induced morphism `R ⟶ U ×_X U` when `φ` is `R`-invariant.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicSpace Limits

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.PreRelation

end AlgebraicGeometry.AlgebraicSpace.PreRelation
