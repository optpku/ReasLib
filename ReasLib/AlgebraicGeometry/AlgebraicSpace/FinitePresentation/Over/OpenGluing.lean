/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Restrict
public import ReasLib.CategoryTheory.Limits.CategoricalPullback.CatCommSqOver
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.FinitePresentation.Over.BaseChange

/-!
# Glueing algebraic spaces of finite presentation along two opens

If `S = U ∪ W` is an open covering of a scheme, base change gives an equivalence
from algebraic spaces of finite presentation over `S` to the 2-fibre product of
those over `U` and over `W` above those over `U ∩ W`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open CategoricalPullback
open scoped CategoricalPullback

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.FinitePresentationOver

variable {S : Scheme.{u}}

end AlgebraicGeometry.AlgebraicSpace.FinitePresentationOver

