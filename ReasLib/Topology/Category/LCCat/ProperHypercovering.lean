/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Topology.Maps.Proper.Basic
public import Mathlib.CategoryTheory.Limits.Constructions.LimitsOfProductsAndEqualizers
public import Mathlib.CategoryTheory.Limits.FullSubcategory
public import Mathlib.Topology.Category.TopCat.Limits.Pullbacks
public import ReasLib.Topology.Category.LCCat.Objects
public import ReasLib.AlgebraicTopology.SimplicialObject.Augmented.Over
public import Mathlib.CategoryTheory.MorphismProperty.Limits
public import ReasLib.AlgebraicTopology.SimplicialObject.Truncated.Matching.Map
public import Mathlib.CategoryTheory.Limits.Constructions.Over.Basic

/-!
# Proper hypercoverings of Hausdorff locally compact spaces

An augmented simplicial space is a proper hypercovering when its degree-zero
augmentation and every relative matching map are proper and surjective.
-/

@[expose] public section

universe u

open CategoryTheory Opposite
open scoped Simplicial

noncomputable section

namespace LCCat

/-- The morphism property of proper surjective maps of Hausdorff locally compact spaces. -/
abbrev properSurjective : MorphismProperty LCCat.{u} :=
  fun _ _ f ↦ IsProperMap f.hom ∧ Function.Surjective f.hom

end LCCat

end
