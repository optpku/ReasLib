/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.Ring.Basic
public import Mathlib.CategoryTheory.Category.Preorder
public import ReasLib.Algebra.WLocalHull.WLocalization

/-!
# Transitions of finite vanishing-pattern algebras

Refinement of finite subsets induces canonical algebra maps between their
vanishing-pattern stages, forming a covariant system of commutative rings.
-/

@[expose] public section

open CategoryTheory

universe u

namespace Algebra.WLocalHull

variable {A : Type u} [CommRing A]

end Algebra.WLocalHull
