/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Adjunction.LeftExact
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Pullbacks
import Mathlib.Tactic.CrossRefAttribute

/-!
# Base change for localized left-exact adjunctions

This leaf owns the category-theoretic comparison between pullback in a slice and the inverse image
of a left-exact adjunction.  It is independent of sites and is therefore reusable for any geometric
morphism presented by a `LeftExactAdjunction`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe uA vA uB vB

namespace CategoryTheory.LeftExactAdjunction.Localization

variable {A : Type uA} [Category.{vA} A] [HasPullbacks A]
variable {B : Type uB} [Category.{vB} B] [HasPullbacks B]

end CategoryTheory.LeftExactAdjunction.Localization
