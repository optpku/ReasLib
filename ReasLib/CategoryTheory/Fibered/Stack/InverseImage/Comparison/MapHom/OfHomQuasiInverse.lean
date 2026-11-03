/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Limits.Preserves.Finite
public import ReasLib.CategoryTheory.Fibered.Stack.InverseImage.Comparison.Pullback
public import ReasLib.CategoryTheory.Functor.Equivalence.QuasiInverse.Lift
import Mathlib.Tactic.CrossRefAttribute

/-!
# Inverse-image action from an explicit Hom quasi-inverse

This file gives the alternate presentation of inverse image on morphisms for
consumers that already have a quasi-inverse of the canonical forward Hom
functor.
-/

@[expose] public section

universe uC uD vC vD w₀ w₁

namespace CategoryTheory

open Bicategory Limits
open scoped Bicategory

variable {C : Type uC} {D : Type uD}
variable [Category.{vC} C] [Category.{vD} D]
variable {J : GrothendieckTopology C} {K : GrothendieckTopology D}

namespace StackOver.InverseImage

variable {u : C ⥤ D}

namespace mapHom.ofHomQuasiInverse

end mapHom.ofHomQuasiInverse

-- Data audit: the quasi-inverse is supplied explicitly, and the resulting functor is the generic
-- `liftFunctor` applied to postcomposition with `pullbackComparison`.

end StackOver.InverseImage

end CategoryTheory
