/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.Inertia.DiagonalComparison.RelativeDiagonal.Construction
public import ReasLib.CategoryTheory.Fibered.PseudoPullback.Projections
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Relative diagonal computations

This module records the object, morphism, and strict functor projections of the
explicit relative diagonal into its self-pseudo-pullback.
-/

open CategoryTheory
open CategoryTheory.Limits
open BasedCategory
open BasedFunctor
open scoped Bicategory

universe uC vC

namespace CategoryTheory

variable {C : Type uC} [Category.{vC} C]

namespace BasedFunctor

variable {X Y : BasedCategory C}

/- Proof strategy: unfold `relativeDiagonal` through its private constructor and read the public
`PseudoPullback.baseObj` projection. -/

/- Proof strategy: unfold only the public owner and use the first object projection of
`PseudoPullback.mk`. -/

/- Proof strategy: unfold only the public owner and use the second object projection of
`PseudoPullback.mk`. -/

/- Proof strategy: expose the comparison projection of the public pseudo-pullback object; its
private construction uses the identity fiber isomorphism. -/

/- Proof strategy: unfold the public owner and read the common base-map projection of
`PseudoPullback.Hom.mk`. -/

/- Proof strategy: unfold the public owner and read the first map projection of
`PseudoPullback.Hom.mk`. -/

/- Proof strategy: unfold the public owner and read the second map projection of
`PseudoPullback.Hom.mk`. -/

end BasedFunctor

end CategoryTheory
