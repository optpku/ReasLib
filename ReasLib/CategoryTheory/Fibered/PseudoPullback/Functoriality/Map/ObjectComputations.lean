/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.PseudoPullback.Functoriality.Map.Construction
import Mathlib.Tactic.CrossRefAttribute

/-!
# Object computations for explicit pseudo-pullback maps

Formulas for the common base, endpoint projections, and comparison isomorphism of a mapped
pseudo-pullback object.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open BasedFunctor
open BasedNatIso
open Functor.Fiber
open CategoricalPullback
open scoped CategoricalPullback
open scoped Bicategory BasedFunctor

universe u v
universe uX₁ vX₁ uY₁ vY₁ uS₁ vS₁
universe uX₂ vX₂ uY₂ vY₂ uS₂ vS₂

namespace CategoryTheory

namespace BasedCategory

variable {C : Type u} [Category.{v} C]

namespace PseudoPullback

noncomputable section

variable {X₁ : BasedCategory.{vX₁, uX₁} C}
variable {Y₁ : BasedCategory.{vY₁, uY₁} C}
variable {S₁ : BasedCategory.{vS₁, uS₁} C}
variable {X₂ : BasedCategory.{vX₂, uX₂} C}
variable {Y₂ : BasedCategory.{vY₂, uY₂} C}
variable {S₂ : BasedCategory.{vS₂, uS₂} C}
variable {F₁ : X₁ ⥤ᵇ S₁} {G₁ : Y₁ ⥤ᵇ S₁}
variable {F₂ : X₂ ⥤ᵇ S₂} {G₂ : Y₂ ⥤ᵇ S₂}

/- Proof strategy: unfold the public `map` owner through its private object constructor and read
the public `baseObj` projection of `mk`. -/

/- Proof strategy: unfold only the public owner and read the first object projection of the
privately assembled `PseudoPullback.mk`. -/

/- Proof strategy: unfold only the public owner and read the second object projection of the
privately assembled `PseudoPullback.mk`. -/

/- Proof strategy: expose the public `comparison` projection of the mapped object; its private
constructor stores exactly this symmetric three-step fiber isomorphism. -/

end
end PseudoPullback

end BasedCategory

end CategoryTheory
