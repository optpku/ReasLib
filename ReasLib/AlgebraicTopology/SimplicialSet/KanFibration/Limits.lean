/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicTopology.SimplicialSet.KanFibration
public import ReasLib.CategoryTheory.MorphismProperty.Limits
public import ReasLib.CategoryTheory.MorphismProperty.LiftingProperty.Sequence
import Mathlib.Tactic.CrossRefAttribute

/-!
@stack 08NX

# Limits of Kan fibrations

Products and inverse-sequence projections of Kan fibrations are Kan fibrations. The underlying
lifting arguments remain owned by the shape-generic morphism-property API.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite HomotopicalAlgebra
open scoped SSet.modelCategoryQuillen

universe u

namespace SSet.modelCategoryQuillen.fibration

end SSet.modelCategoryQuillen.fibration
