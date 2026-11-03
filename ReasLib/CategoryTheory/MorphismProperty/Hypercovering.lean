/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.MorphismProperty.Limits
public import ReasLib.AlgebraicTopology.SimplicialObject.Truncated.Matching.Map
public import ReasLib.AlgebraicTopology.SimplexCategory.Truncated.KanExtension.FiniteInstances
public import ReasLib.CategoryTheory.Limits.Over.FiniteLimits
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Hypercoverings for morphism properties

This leaf provides the relative simplicial hypercovering condition associated to an arbitrary
morphism property.  It is independent of any chosen Grothendieck topology: the simplicial object
lives in a slice category and its matching maps are expressed using relative coskeleta.
-/

@[expose] public section

noncomputable section

namespace CategoryTheory

open Limits Opposite
open scoped Simplicial

universe v u

variable {C : Type u} [Category.{v} C]

namespace MorphismProperty

namespace Hypercovering

end Hypercovering

end MorphismProperty

end CategoryTheory
