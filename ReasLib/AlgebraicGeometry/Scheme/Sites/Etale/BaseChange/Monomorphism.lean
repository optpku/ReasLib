/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.BaseChange.Condition
public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.CategoryTheory.Preadditive.Injective.Basic
public import Mathlib.CategoryTheory.Sites.Whiskering

/-!
# Module-valued sheaves and étale base change

This module re-exports the étale base-change setup along with categories of
modules, injective objects in preadditive categories, and change of
coefficients for sheaves by composition with a functor.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Etale.BaseChange

variable {X S X' Y S' T : Scheme.{u}}

end AlgebraicGeometry.Scheme.Etale.BaseChange

end
