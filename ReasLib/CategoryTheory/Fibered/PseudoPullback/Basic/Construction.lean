/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.BasedCategory.Basic
public import ReasLib.CategoryTheory.Fibered.BasedCategory.Fiber
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic
import Mathlib.Tactic.CrossRefAttribute

/-!
# Construction of pseudo-pullbacks of categories over a base

This leaf owns the private carrier and category structure of the explicit pseudo-pullback of two
based functors, together with its public constructor and structural accessors. Computation rules
and naturality statements are deliberately kept in the sibling `Computations` and `Naturality`
leaves, so clients can choose the lightest interface that supplies their proof API.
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

universe u v w vB uX vX uY vY uS vS

namespace CategoryTheory

open Bicategory

namespace BasedCategory

variable {C : Type u} [Category.{v} C]
variable {X : BasedCategory.{vX, uX} C}
variable {Y : BasedCategory.{vY, uY} C}
variable {S : BasedCategory.{vS, uS} C}
variable (F : X ⥤ᵇ S) (G : Y ⥤ᵇ S)

namespace PseudoPullback

namespace Obj

-- Proof strategy: destruct P and extract verticality from its fiber-isomorphism component.

end Obj

namespace HomData

-- Proof strategy: recover the base-map equality from hfst and the IsHomLift factorization,
-- then apply structure extensionality.

end HomData

namespace Implementation

-- Proof strategy: unfold Obj.comparison and simplify both functorial identity maps.

-- Proof strategy: apply IsHomLift.id to the stored first projection equality.

-- Proof strategy: apply IsHomLift.id to the stored second projection equality.

-- Proof strategy: horizontally compose φ.comm and ψ.comm, then rewrite by functoriality.

-- Proof strategy: use closure of IsHomLift under composition.

-- Proof strategy: use closure of IsHomLift under composition.

-- Proof strategy: apply HomData.ext and simplify the two component maps.

-- Proof strategy: apply HomData.ext and simplify the two component maps.

-- Proof strategy: apply HomData.ext and use associativity in X.obj and Y.obj.

-- Proof strategy: unfold the implementation identity morphism.

-- Proof strategy: unfold implementation composition.

end Implementation

end PseudoPullback
end BasedCategory
end CategoryTheory
