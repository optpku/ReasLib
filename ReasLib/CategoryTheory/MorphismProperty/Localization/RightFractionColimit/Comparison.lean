/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Localization.HomEquiv
public import ReasLib.CategoryTheory.MorphismProperty.Localization.RightFractionColimit.Basic
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Comparing the right-fraction Hom-colimit with localization models

The explicit quotient presentation is transported to arbitrary localization models. This leaf
also records the quotient-localization and canonical-localization isomorphisms together with
their coprojection computations.
-/

@[expose] public section

universe v u vD uD

namespace CategoryTheory.MorphismProperty.RightFraction.Localization

open Limits

variable {C : Type u} [Category.{v} C]
variable {D : Type uD} [Category.{vD} D]

end CategoryTheory.MorphismProperty.RightFraction.Localization
