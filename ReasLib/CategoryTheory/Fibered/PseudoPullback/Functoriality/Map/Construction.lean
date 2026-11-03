/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.PseudoPullback.Projections
public import ReasLib.CategoryTheory.Fibered.BasedCategory.Cospan.Basic.Fiber
public import ReasLib.CategoryTheory.Limits.CategoricalPullback.Map
import Mathlib.Tactic.CrossRefAttribute

/-!
# Construction of maps between explicit pseudo-pullbacks

The componentwise owner induced by a based cospan transformation, together with its strict
compatibility with the common base projection.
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

namespace Implementation

/- Proof strategy: unfold `mapObj`; reassociate the three comparison factors and paste the
naturality squares of `ψ.leftIso` and `ψ.rightIso` around the image under `ψ.base` of
`comm F₁ G₁ φ`. -/

-- Proof strategy: combine the source lift instance with preservation of lifts by ψ.left.

-- Proof strategy: combine the source lift instance with preservation of lifts by ψ.right.

/- Proof strategy: apply `hom_ext`; both projected components reduce to functoriality of
`ψ.left` and `ψ.right`, while the common base component is definitionally unchanged. -/

/- Proof strategy: apply `hom_ext`; use `Functor.map_comp` independently on the left and right
components. The pseudo-pullback comparison law is proof-valued and disappears under
extensionality. -/

end Implementation

end

end PseudoPullback

end BasedCategory

end CategoryTheory
