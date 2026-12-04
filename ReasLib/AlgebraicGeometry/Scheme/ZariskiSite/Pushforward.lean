/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.ZariskiSite.Pullback
public import Mathlib.CategoryTheory.Sites.Abelian
public import Mathlib.CategoryTheory.Limits.ExactFunctor

/-!
# Pushforward on small Zariski sites

This module collects the ingredients for studying direct image of abelian sheaves
on small Zariski sites. It exports base change of open immersions along a scheme
morphism, Mathlib's abelian sheaf category API, and the API for left and right
exact functors.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

noncomputable section

universe u v

namespace AlgebraicGeometry.Scheme

end AlgebraicGeometry.Scheme
