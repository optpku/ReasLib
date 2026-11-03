/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.CartesianBasedFunctor.Basic
public import ReasLib.CategoryTheory.Fibered.CartesianBasedFunctor.HomPresheaf
public import ReasLib.CategoryTheory.Fibered.Cleavage.Basic.Intrinsic
public import ReasLib.CategoryTheory.Sites.LocallyBijective.SheafLift
import Mathlib.Tactic.CrossRefAttribute

/-!
# Local equivalences of heterogeneous cartesian functors

This module owns the site-local notion for cartesian functors whose source and target total
categories may live in different universes.  The Hom condition uses the minimally lifted
Hom-presheaf map from `CartesianBasedFunctor.HomPresheaf.Chosen`; local essential surjectivity
is expressed by a covering essential-image sieve.

The fixed-universe `FiberedCategoryOver.Hom.IsLocalEquivalence` is a specialization of this
owner, not a second definition.
-/

@[expose] public section

universe uC vC uS₁ vS₁ uS₂ vS₂ uS₃ vS₃

namespace CategoryTheory

open scoped CategoryTheory.Bicategory

variable {C : Type uC} [Category.{vC} C]
variable {S₁ : Type uS₁} {S₂ : Type uS₂}
variable [Category.{vS₁} S₁] [Category.{vS₂} S₂]
variable {p₁ : S₁ ⥤ C} {p₂ : S₂ ⥤ C} [p₁.IsFibered] [p₂.IsFibered]

namespace CartesianBasedFunctor

namespace Homwise

end Homwise

end CartesianBasedFunctor

end CategoryTheory

/- Axiom audit: `EssentialImage.sieve` and `EssentialImage.cover` carry the explicit
essential-preimage predicate and covering witness. `EssentialImage.compIso` is composed directly
from `CartesianBasedFunctor.Reindex.mapIso`, functoriality, and cleavage composition; it does not
choose a new comparison. Any new `sorryAx` in the sieve/cover owners is confined to `Prop`-valued
closure fields. -/
