/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Limits.FormalCoproduct.Presheaf
public import ReasLib.CategoryTheory.Sites.Family.FormalCoproduct
public import ReasLib.AlgebraicTopology.SimplicialObject.Augmented.Over
public import Mathlib.CategoryTheory.MorphismProperty.Limits
public import ReasLib.AlgebraicTopology.SimplicialObject.Truncated.Matching.Map
public import Mathlib.CategoryTheory.Limits.Constructions.LimitsOfProductsAndEqualizers
public import Mathlib.CategoryTheory.Limits.Constructions.Over.Basic
public import ReasLib.CategoryTheory.Sites.Presheaf.LocallySurjective
public import ReasLib.CategoryTheory.Sites.Simplicial.Augmented
import Mathlib.Tactic.CrossRefAttribute

/-!
# Local hypercovers of presheaves

This leaf specializes the generic local-hypercover predicate to augmentations by simplicial
semi-representable families. Terminal-target specializations, sheafification consequences, and
homology consequences live in separate leaves.
-/

@[expose] public section

noncomputable section

universe w v u

namespace CategoryTheory

open Limits Opposite
open scoped CategoryTheory.SemiRepresentableFamily Simplicial

variable {C : Type u} [Category.{v} C]

/-- The simplicial presheaf represented by a simplicial semi-representable family. -/
noncomputable abbrev hypercoveringPresheaf (K : SimplicialObject (SR(C))) :
    SimplicialObject (Cᵒᵖ ⥤ Type (max w v)) :=
  K ⋙ Limits.FormalCoproduct.toPresheaf

/-- The augmented simplicial presheaf determined by a simplicial semi-representable family and
an augmentation to `𝒢`. -/
@[stacks 09VU "augmented presheaf of a semi-representable family"]
def hypercoveringAugmentedPresheaf
    {𝒢 : Cᵒᵖ ⥤ Type (max w v)}
    (K : SimplicialObject (SR(C)))
    (augmentation : hypercoveringPresheaf K ⟶
      (SimplicialObject.const (Cᵒᵖ ⥤ Type (max w v))).obj 𝒢) :
    SimplicialObject.Augmented (Cᵒᵖ ⥤ Type (max w v)) where
  left := hypercoveringPresheaf K
  right := 𝒢
  hom := augmentation

section Target

variable (J : GrothendieckTopology C)

/-- The degree-`0` local-surjectivity condition for an augmentation by a simplicial
semi-representable family. -/
abbrev HypercoveringOf.ZeroLocallySurjective
    {𝒢 : Cᵒᵖ ⥤ Type (max w v)}
    (simplicial : SimplicialObject (SR(C)))
    (augmentation : hypercoveringPresheaf simplicial ⟶
      (SimplicialObject.const (Cᵒᵖ ⥤ Type (max w v))).obj 𝒢) : Prop :=
  Presheaf.IsLocallySurjective J
    (hypercoveringAugmentedPresheaf simplicial augmentation).zeroMap

end Target

namespace HypercoveringOf

variable {J : GrothendieckTopology C} {𝒢 : Cᵒᵖ ⥤ Type (max w v)}

end HypercoveringOf

end CategoryTheory
