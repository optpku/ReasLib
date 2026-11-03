/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.ChangeOfBase.RestrictionProduct
import StacksCheckRecall

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits Opposite

universe u

/- Lemma 65.16.4
Restriction of an fppf sheaf along a morphism of base schemes is algebraic if and only if
its product with the representable presheaf of that morphism is algebraic.
-/

