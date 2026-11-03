/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.PolynomialSite.Terminal
public import Mathlib.CategoryTheory.Abelian.Basic
public import Mathlib.CategoryTheory.Limits.ExactFunctor
public import Mathlib.CategoryTheory.Limits.HasLimits
public import Mathlib.CategoryTheory.Products.Basic

/-!
# Lower shriek on a polynomial algebra

The colimit functor on presheaves on the opposite polynomial site is exact and
naturally isomorphic to evaluation at the identity augmentation.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits

noncomputable section

universe u v w

namespace Algebra.PolynomialSite

variable (A B : Type u) [CommRing A] [CommRing B] [Algebra A B] [IsPolynomial A B]

variable (𝒜 : Type v) [Category.{w} 𝒜] [Abelian 𝒜]
  [HasColimitsOfShape (PolynomialSite A B)ᵒᵖ 𝒜]

end Algebra.PolynomialSite
