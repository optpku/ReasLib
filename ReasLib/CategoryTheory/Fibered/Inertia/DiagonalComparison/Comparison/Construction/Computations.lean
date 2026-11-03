/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.Inertia.DiagonalComparison.Comparison.Construction.Naturality
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Relative inertia diagonal-comparison computations

This leaf exposes the object, morphism, and inner-automorphism projections of
`BasedFunctor.RelativeInertia.diagonalComparison`.  The construction and naturality owners are
available through the preceding focused imports without requiring this readout layer.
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

open Functor.Fiber

variable {X Y : BasedCategory C}

/- Proof strategy: unfold `RelativeInertia.diagonalComparison` through its private constructor and
read the public outer `PseudoPullback.baseObj` projection. -/

/- Proof strategy: read the first object projection of the outer public pseudo-pullback object. -/

/- Proof strategy: read the second object projection of the outer public pseudo-pullback object. -/

/- Proof strategy: read the common base-map projection of the outer
`PseudoPullback.Hom.mk`. -/

/- Proof strategy: read the first map projection of the outer `PseudoPullback.Hom.mk`. -/

/- Proof strategy: read the second map projection of the outer `PseudoPullback.Hom.mk`. -/

/- Proof strategy: expose the inner pseudo-pullback morphism stored by the outer comparison and
read its common base-map projection. -/

/- Proof strategy: expose the inner pseudo-pullback morphism and read the first projection of its
public `PseudoPullback.Hom.mk` representation. -/

/- Proof strategy: expose the inner pseudo-pullback morphism and read the second projection of its
public `PseudoPullback.Hom.mk` representation. -/

end BasedFunctor

end CategoryTheory
