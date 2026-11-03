/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Kunneth

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory
open AlgebraicGeometry.RingedSpace.Hom
open scoped RingedSpace.Hom RingedSpaceDerivedPullback RingedSpaceDerivedPushforward

universe u

/- 36.23.0.1: The canonical morphism
`R(a)_* K ⊗ R(b)_* M ⟶ R(f)_* (L(p)^* K ⊗ L(q)^* M)` for `f = p ≫ a = q ≫ b`. -/

