/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Widesubcategory
public import ReasLib.CategoryTheory.Fibered.CategoryOver.Fiber.Cartesian
public import ReasLib.CategoryTheory.Fibered.Groupoids.Hom
public import ReasLib.CategoryTheory.Fibered.StronglyCartesian.Property
public import ReasLib.CategoryTheory.MorphismProperty.WideSubcategory.Restriction
import Mathlib.Tactic.CrossRefAttribute

/-!
# The wide subcategory of strongly cartesian morphisms

For a functor `p : S ⥤ C`, the morphisms strongly cartesian over their own image form a
multiplicative morphism property.  Restricting `p` to the corresponding wide subcategory gives a
canonical category fibred in groupoids whenever `p` is fibred.

The construction below acts on objects and cartesian `1`-morphisms. It is deliberately not
packaged as a pseudofunctor on all of `FiberedCategoryOver C`: a general vertical `2`-morphism need
not have strongly cartesian components, so it need not restrict to the associated groupoids.
-/

@[expose] public section

universe v₁ v₂ v₃ u₁ u₂ u₃

namespace CategoryTheory

open Functor IsStronglyCartesian

variable {C : Type u₁} {S : Type u₂} [Category.{v₁} C] [Category.{v₂} S]

namespace Functor.IsStronglyCartesian

/- Proof strategy: in both directions use `IsHomLift.of_fac`; after unfolding `projection`, the
endpoint and factorization equations are the same. -/

/- Proof strategy: apply the universal property of `φ.hom`, transfer lift conditions with
`projection_isHomLift_iff`, and use cancellation of strongly cartesian composites to show that the
unique ambient factor belongs to the wide subcategory. -/

/- Proof strategy: choose strongly cartesian lifts from fibredness of `p`; they are morphisms of
`subcategory p`.  The theorem `projectionMap` makes every restricted morphism strongly cartesian,
which supplies `IsFibered.InGroupoids.iff_isFibered_allStronglyCartesian`. -/

end Functor.IsStronglyCartesian

namespace FiberedCategoryOver

namespace associatedGroupoid

namespace inclusionBased

end inclusionBased

end associatedGroupoid

/- Data audit: `associatedGroupoid` uses the explicit strongly-cartesian wide subcategory.
`inclusionBased` is the canonical wide-subcategory inclusion over the base, and `inclusion`
only attaches its strongly-cartesian preservation proof. No object, morphism, or functor data are
selected by a proof placeholder. -/

end FiberedCategoryOver

namespace CartesianBasedFunctor.AssociatedGroupoid

variable {S₁ : Type u₂} {S₂ : Type u₃}
variable [Category.{v₂} S₁] [Category.{v₃} S₂]
variable {p₁ : S₁ ⥤ C} {p₂ : S₂ ⥤ C}

namespace functor

end functor

namespace basedFunctor

end basedFunctor

end CartesianBasedFunctor.AssociatedGroupoid

namespace FiberedCategoryOver.associatedGroupoid

variable {X Y : FiberedCategoryOver.{u₁, v₁, u₂, v₂} C}

end FiberedCategoryOver.associatedGroupoid

end CategoryTheory
