/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.PropertyA
public import ReasLib.CategoryTheory.Sites.LocallySurjective
public import Mathlib.CategoryTheory.Limits.ExactFunctor

/-!
# Ingredients for exactness of integral étale pushforward

This module re-exports direct image for abelian sheaves on the small
étale site and Property (A), a pointwise lifting condition expressed
using a coproduct decomposition after étale base change. It also
re-exports local surjectivity for maps of sheaves and the categorical
notions of left and right exact functors.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u w

namespace AlgebraicGeometry

namespace Scheme.SmallEtaleDirectImage

end Scheme.SmallEtaleDirectImage

namespace SmallAbelianPushforward

end SmallAbelianPushforward

end AlgebraicGeometry
