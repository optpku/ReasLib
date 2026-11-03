/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.Inertia.Square.Bilimit.Construction
import Mathlib.Tactic.CrossRefAttribute

/-!
# Bilimit cone computations for the relative-inertia square

This module exposes the definitional projection formulas for the canonical
relative-inertia pseudo-pullback cone.
-/

@[expose] public section

universe u v w vB

namespace CategoryTheory
namespace BasedCategory

open BasedNatIso BasedNatTrans
open scoped Bicategory BasedFunctor

variable {C : Type u} [Category.{v} C]
variable {X Y : BasedCategory.{max v vB, max w (max u (max v vB))} C}

namespace RelativeInertia

namespace Square

/- Proof strategy: unfold `cone`. -/

/- Proof strategy: unfold `cone`. -/

/- Proof strategy: unfold `cone`. -/

/- Proof strategy: unfold `cone`. -/

end Square

end RelativeInertia

end BasedCategory
end CategoryTheory
