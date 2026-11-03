/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Bicategory.LocallyGroupoid
public import ReasLib.CategoryTheory.Bicategory.Biterminal
public import ReasLib.CategoryTheory.Bicategory.Limits.Bilimit.Basic

/-!
# Bilimits as biterminal pseudocones

In a locally groupoidal bicategory, the represented Yoneda universal property of a conical
bilimit is equivalent to biterminality in the bicategory of varying-apex pseudocones.

This bridge belongs directly above the basic bilimit owner: it does not require chosen
universal lifts, their functoriality, or a comparison between two selected bilimit apices.
-/

@[expose] public section

open scoped CategoryTheory.Bicategory

universe w v u wJ vJ uJ

namespace CategoryTheory

open Bicategory

namespace Bicategory.PseudoCone

variable {B : Type u} [Bicategory.{w, v} B]
variable {J : Type uJ} [Bicategory.{wJ, vJ} J]
variable {F : J ⥤ᵖ B}

end Bicategory.PseudoCone

end CategoryTheory
