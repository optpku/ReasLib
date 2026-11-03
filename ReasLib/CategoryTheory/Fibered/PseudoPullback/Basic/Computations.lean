/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.PseudoPullback.Basic.Construction

/-!
# Computation API for explicit pseudo-pullbacks

This leaf owns the constructor, projection, identity, composition, and lifting formulas for the
explicit pseudo-pullback. It deliberately depends only on the construction leaf, making it the
smallest general-purpose import for downstream objectwise and morphismwise calculations.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open BasedFunctor
open BasedNatIso
open Functor.IsHomLift
open Functor.Fiber
open CategoricalPullback
open scoped CategoricalPullback
open scoped Bicategory BasedFunctor

universe u v w vB uX vX uY vY uS vS

namespace CategoryTheory

open Bicategory

namespace BasedCategory

variable {C : Type u} [Category.{v} C]
variable {X : BasedCategory.{vX, uX} C}
variable {Y : BasedCategory.{vY, uY} C}
variable {S : BasedCategory.{vS, uS} C}
variable {F : X ⥤ᵇ S} {G : Y ⥤ᵇ S}

namespace PseudoPullback

-- Proof strategy: coerce P to the private object carrier and use its internal lift instance.

-- Proof strategy: unfold PseudoPullback, its baseFunctor, and baseObj.

-- Proof strategy: unfold PseudoPullback, its baseFunctor, and baseMap.

/- Proof strategy: unfold the public views and use the implementation identity law; the resulting
component equality is definitionally `rfl`. -/

/- Proof strategy: unfold the public views and use the implementation composition law; the
resulting component equality is definitionally `rfl`. -/

/- Proof strategy: unfold the public views and use the implementation identity law; the resulting
component equality is definitionally `rfl`. -/

/- Proof strategy: unfold the public views and use the implementation composition law; the
resulting component equality is definitionally `rfl`. -/

-- Proof strategy: extract fst_isHomLift from the implementation morphism.

-- Proof strategy: extract snd_isHomLift from the implementation morphism.

end PseudoPullback
end BasedCategory
end CategoryTheory
