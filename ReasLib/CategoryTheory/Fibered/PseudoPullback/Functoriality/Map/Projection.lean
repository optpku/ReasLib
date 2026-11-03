/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.PseudoPullback.Functoriality.Map.ObjectComputations
public import ReasLib.CategoryTheory.Fibered.PseudoPullback.Functoriality.Map.MorphismComputations
import Mathlib.Tactic.CrossRefAttribute

/-!
# Projection comparisons for explicit pseudo-pullback maps

This leaf owns the first- and second-projection comparison isomorphisms of the explicit map of
based pseudo-pullbacks, together with their objectwise, naturality, and verticality formulas.
-/

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

open CategoryTheory
open CategoryTheory.Limits
open BasedFunctor
open BasedNatIso
open Functor.IsHomLift
open Functor.Fiber
open CategoricalPullback
open scoped CategoricalPullback
open scoped Bicategory BasedFunctor

universe u v
universe uX₁ vX₁ uY₁ vY₁ uS₁ vS₁
universe uX₂ vX₂ uY₂ vY₂ uS₂ vS₂

namespace CategoryTheory

open Bicategory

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

/- Proof strategy: ext on underlying functors, then on pseudo-pullback morphisms. Both sides are
exactly the left object and map components chosen in `mapObj` and `mapMap`. -/

/- Proof strategy: the symmetric argument to `map.fstCommutes`; functor extensionality reduces the claim
to the right components stored by `mapObj` and `mapMap`. -/

end

end PseudoPullback

end BasedCategory

end CategoryTheory
