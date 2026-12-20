/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.CategoryTheory.Fibered.BasedCategory.Fiber

/-!
# Based natural isomorphisms

This module supplies ordinary and fiberwise computations for natural isomorphisms between based
functors, including construction from vertical objectwise components.
-/

@[expose] public section

namespace CategoryTheory

open BasedCategory
open BasedFunctor
open BasedNatTrans
open Functor.IsHomLift
open scoped Bicategory

universe u v uS uX uY vS vX vY

variable {C : Type u} [Category.{v} C]

namespace BasedNatIso

variable {X : BasedCategory.{vX, uX} C} {Y : BasedCategory.{vY, uY} C}
variable {F G H : X ⥤ᵇ Y}

/-- Forget a based natural isomorphism to the corresponding natural isomorphism between
underlying total-category functors. This is the neutral data owner used by all more specialized
fibred-category forgetful APIs. -/
def toNatIso (e : F ≅ G) : F.toFunctor ≅ G.toFunctor :=
  (BasedNatTrans.forgetful X Y).mapIso e

/-- Construct a based natural isomorphism from objectwise isomorphisms, forward naturality, and
verticality over the identity. Inverse naturality and inverse verticality are derived by the
canonical ordinary and based isomorphism constructors. -/
def ofComponents
    (e : ∀ x : X.obj, F.obj x ≅ G.obj x)
    (naturality : ∀ {x y : X.obj} (f : x ⟶ y),
      F.map f ≫ (e y).hom = (e x).hom ≫ G.map f)
    (isHomLift : ∀ x : X.obj,
      Y.p.IsHomLift (𝟙 (X.p.obj x)) (e x).hom) :
    F ≅ G :=
  BasedNatIso.mkNatIso
    (NatIso.ofComponents e naturality)
    isHomLift

end BasedNatIso

end CategoryTheory
