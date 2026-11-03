/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.Stack.InverseImage.Comparison.MapHom.Direct
import Mathlib.Tactic.CrossRefAttribute

/-!
# Global choices for inverse-image pseudofunctoriality

An inverse-image stack and the inverse to its stackification precomposition functor are not
canonical data.  This file collects those choices for every stack and every Hom category, while
leaving bicategorical identity and composition coherence to a separate owner.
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

namespace PseudofunctorChoice.mapFunctor

end PseudofunctorChoice.mapFunctor

namespace PseudofunctorChoice.prelax

end PseudofunctorChoice.prelax

-- Data audit: every inverse-image stack and Hom quasi-inverse is an explicit field. The removed
-- Hom inversion field was proposition-valued and is supplied by the canonical localization API.

end StackOver.InverseImage

end CategoryTheory
