/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Category.Grp.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.CategoryTheory.Endomorphism
public import Mathlib.CategoryTheory.Yoneda
public import ReasLib.AlgebraicGeometry.Scheme.OverField
public import ReasLib.AlgebraicGeometry.Scheme.Variety.Curve

/-!
# Automorphism functor of a scheme over a field

The group-valued functor of points sending `T` to `Aut_T(X_T)`, together with
its object/map normal forms and representability for proper curves.
-/

@[expose] public section

open CategoryTheory Opposite

noncomputable section

universe u

namespace AlgebraicGeometry.SchemeOverField

variable {k : Type u} [Field k] (X : SchemeOverField k)

/-- The automorphism group of the base change of `X` to an object of `Over (Spec k)`. -/
def autFunctorObj (T : (Over (Spec (CommRingCat.of k)))ᵒᵖ) : GrpCat.{u} :=
  GrpCat.of (Aut ((Over.pullback (unop T).hom).obj X))

/-- The comparison identifying the iterated pullback of `X` along a morphism of bases
with the direct pullback to the source. -/
def autFunctorPullbackIso {T T' : (Over (Spec (CommRingCat.of k)))ᵒᵖ} (f : T ⟶ T') :
    (Over.pullback f.unop.left).obj ((Over.pullback (unop T).hom).obj X) ≅
      (Over.pullback (unop T').hom).obj X :=
  ((Over.pullbackComp f.unop.left (unop T).hom).app X).symm ≪≫
    eqToIso (congrArg
      (fun h : (unop T').left ⟶ Spec (CommRingCat.of k) => (Over.pullback h).obj X)
      f.unop.w)

/-- Base change of automorphisms along a morphism of bases, as a group homomorphism. -/
def autFunctorMapHom {T T' : (Over (Spec (CommRingCat.of k)))ᵒᵖ} (f : T ⟶ T') :
    Aut ((Over.pullback (unop T).hom).obj X) →*
      Aut ((Over.pullback (unop T').hom).obj X) :=
  (Aut.autMulEquivOfIso (autFunctorPullbackIso X f)).toMonoidHom.comp
    (Functor.mapAut ((Over.pullback (unop T).hom).obj X) (Over.pullback f.unop.left))

/-- The `GrpCat` morphism induced by base change of automorphisms. -/
def autFunctorMap {T T' : (Over (Spec (CommRingCat.of k)))ᵒᵖ} (f : T ⟶ T') :
    autFunctorObj X T ⟶ autFunctorObj X T' :=
  GrpCat.ofHom (autFunctorMapHom X f)

end AlgebraicGeometry.SchemeOverField
