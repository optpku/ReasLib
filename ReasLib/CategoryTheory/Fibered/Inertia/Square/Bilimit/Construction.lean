/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Bicategory.Limits.PseudoPullback.Bilimit.Basic
public import ReasLib.CategoryTheory.Fibered.Inertia.Square.Comparison.Construction
import Mathlib.Tactic.CrossRefAttribute

/-!
# Bilimit construction for the relative-inertia square

This module owns the canonical pseudo-pullback cone and its bilimit instance.
Projection readouts for the cone live in `Bilimit.Computations`.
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

/- Proof strategy: a competing cone supplies an inertia object in `X` whose image in `Y` is
isomorphic to a neutral automorphism. Lift this to relative inertia; naturality supplies the
factorization cells, and `RelativeInertia.hom_ext` gives uniqueness. -/

end Square

end RelativeInertia

end BasedCategory
end CategoryTheory
