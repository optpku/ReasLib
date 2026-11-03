/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Sites.Continuous
public import Mathlib.CategoryTheory.Sites.GlobalSections
public import ReasLib.CategoryTheory.Limits.ChangeOfIndex

/-!
# Naturality of global sections under direct image

This module provides the canonical comparison from global sections on a source site to global
sections after direct image along a continuous functor of sites.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open Opposite

noncomputable section

universe uC vC uD vD uA vA

namespace CategoryTheory

section

variable {C : Type uC} [Category.{vC} C]
variable {D : Type uD} [Category.{vD} D]
variable {A : Type uA} [Category.{vA} A]

namespace Sheaf

end Sheaf

end

end CategoryTheory
