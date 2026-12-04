/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Sites.Pullback
public import Mathlib.CategoryTheory.Sites.CoverPreserving
public import Mathlib.CategoryTheory.Limits.Constructions.LimitsOfProductsAndEqualizers

/-!
# Sheaf pullback and finite limits

This module re-exports Mathlib's sheaf pullback and its adjunction with pushforward,
including finite-limit preservation for representably flat functors between sites.
It also re-exports the theory of cover-preserving functors and the construction of
finite limits from finite products and equalizers, with the corresponding
preservation results.
-/

@[expose] public section

open CategoryTheory Limits

universe v

namespace CategoryTheory.Functor

variable {C D : Type v} [SmallCategory C] [SmallCategory D]
variable (u : C ⥤ D) (J : GrothendieckTopology C) (K : GrothendieckTopology D)

namespace SheafPullback

end SheafPullback

end CategoryTheory.Functor
