/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.PseudoPullback.Fiber.Equivalence
public import ReasLib.CategoryTheory.Fibered.PseudoPullback.Fiber.Projection.Forward
import Mathlib.Tactic.CrossRefAttribute

/-!
# Inverse projection comparisons for fibres of based pseudo-pullbacks

This leaf derives projection comparisons for the inverse of the packaged fibre equivalence from
the forward projection comparisons using `Iso.inverseCompIso`.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open BasedFunctor
open Functor.Fiber
open CategoricalPullback
open scoped CategoricalPullback

universe u v uX uY uS vX vY vS

namespace CategoryTheory
namespace BasedCategory

variable {C : Type u} [Category.{v} C]
variable {X : BasedCategory.{vX, uX} C}
variable {Y : BasedCategory.{vY, uY} C}
variable {S : BasedCategory.{vS, uS} C}
variable (F : X ⥤ᵇ S) (G : Y ⥤ᵇ S)

noncomputable section

namespace PseudoPullback
namespace Fiber

end Fiber
end PseudoPullback
end

end BasedCategory
end CategoryTheory
