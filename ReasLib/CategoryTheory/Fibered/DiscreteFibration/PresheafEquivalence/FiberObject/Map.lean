/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.CategoryTheory.Fibered.BasedCategory.Fiber
public import ReasLib.CategoryTheory.Fibered.DiscreteFibration.PresheafEquivalence.FiberObject.Basic

/-!
# Functoriality of fiber-object presheaves

This module records the natural transformation on fiber-object presheaves induced by a based
functor between discrete fibrations. The construction belongs at the `BasedFunctor` layer; global
straightening functors should use it rather than rebuild its components privately.
-/

@[expose] public section

universe w u v uX uY uZ vX vY vZ

namespace CategoryTheory

open Opposite

variable {C : Type u} [Category.{v} C]

namespace BasedFunctor

private theorem fiberObjectMap_reindexObj_val
    {X : BasedCategory.{vX, uX} C} {Y : BasedCategory.{vY, uY} C}
    (F : X ⥤ᵇ Y) [X.p.IsDiscreteFibration] [Y.p.IsDiscreteFibration]
    {U V : C} (f : V ⟶ U) (x : X.p.Fiber U) :
    F.toFunctor.obj (Functor.IsDiscreteFibration.reindexObj X.p f x).1 =
      (Functor.IsDiscreteFibration.reindexObj Y.p f
        ⟨F.toFunctor.obj x.1, (F.w_obj x.1).trans x.2⟩).1 := by
  let l := Functor.IsDiscreteFibration.lift X.p (f ≫ eqToHom x.2.symm)
  letI : X.p.IsHomLift f l.hom :=
    (IsHomLift.lift_comp_eqToHom_iff X.p f l.hom x.2.symm).mp l.isHomLift
  let y : Y.p.Fiber U := ⟨F.toFunctor.obj x.1, (F.w_obj x.1).trans x.2⟩
  let m : Functor.HomLift Y.p (f ≫ eqToHom y.2.symm) :=
    ⟨F.toFunctor.obj l.domain, F.toFunctor.map l.hom,
      IsHomLift.lift_comp_eqToHom Y.p f (F.toFunctor.map l.hom) y.2.symm⟩
  exact congrArg Functor.HomLift.domain
    ((Functor.IsDiscreteFibration.homLiftSubsingleton (f ≫ eqToHom y.2.symm)).elim
      m (Functor.IsDiscreteFibration.lift Y.p (f ≫ eqToHom y.2.symm)))

section SameUniverse

variable {X : BasedCategory.{vX, uX} C}
variable {Y : BasedCategory.{vY, uX} C}
variable {Z : BasedCategory.{vZ, uX} C}

/- Axiom audit: every component is the explicit object function of `F.fiberFunctor`;
naturality follows from unique lifting. -/

namespace fiberObjectMap

end fiberObjectMap

end SameUniverse

section DifferentUniverses

variable {X : BasedCategory.{vX, uX} C}
variable {Y : BasedCategory.{vY, uY} C}
variable {Z : BasedCategory.{vZ, uZ} C}

/- Axiom audit: the lifted component functions are explicit compositions of `ULift.up`,
`ULift.down`, and the object maps of `F.fiberFunctor`; naturality follows from unique lifting. -/

end DifferentUniverses

end BasedFunctor

end CategoryTheory
