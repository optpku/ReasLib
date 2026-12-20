/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

import Init
public import Mathlib.Algebra.DualNumber
public import Mathlib.RingTheory.DualNumber
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import ReasLib.AlgebraicGeometry.Scheme.Gluing.Points

/-!
# Tangent pullbacks and dual-number skyscraper sheaves

For a morphism of algebraic schemes over an algebraically closed field,
`IsTangentPullback` characterizes a sheaf map from the pushed-forward structure
sheaf to a dual-number skyscraper at a rational point. The tangent map must
send the closed point of the dual-number spectrum to a point over that rational
point, and the map on the support stalk must agree with the induced stalk map.

The module also defines the logarithmic derivative `b / a` of a dual-number
unit `a + bε` and realizes scalars and dual numbers as global sections of their
respective additive skyscraper sheaves.
-/

open CategoryTheory CategoryTheory.Limits TopCat TopologicalSpace
open TopCat.Sheaf
open TopCat.Sheaf.Skyscraper
open scoped AlgebraicGeometry DualNumber

universe u

@[expose] public section

noncomputable section

namespace AlgebraicGeometry

/-- The coefficient of `ε` in a unit `a + bε` is `b`, while its logarithmic derivative is `b / a`.
This is the underlying function of the dlog map used on the right of the units sequence. -/
def dualNumberDlog {k : Type u} [Field k] (u : (DualNumber k)ˣ) : k :=
  u.val.snd / u.val.fst

/-- The dual-number local ring structure used to evaluate `vartheta` at its closed point. -/
instance dualNumber_isLocalRing {k : Type u} [Field k] : IsLocalRing (DualNumber k) :=
  inferInstance

/-- A sheaf morphism to the dual-number skyscraper is the pullback induced by `vartheta` when
its map on the support stalk is the canonical map of the scheme morphism. -/
def IsTangentPullback
    {k : Type u} [Field k] [IsAlgClosed k]
    (X X' : SchemeOverField k) [Algebraic X] [Algebraic X']
    (f : X' ⟶ X)
    (vartheta : Spec (CommRingCat.of (DualNumber k)) ⟶ X'.left)
    (x : SchemeOverField.point k ⟶ X)
    (pullback : (TopCat.Sheaf.pushforward CommRingCat f.left.base).obj X'.left.sheaf ⟶
      pointRingSheaf X.left
        (SchemeOverField.rationalPoint x (IsLocalRing.closedPoint k)) (DualNumber k)) : Prop :=
  ∃ hpx : f.left (vartheta (IsLocalRing.closedPoint (DualNumber k))) =
      SchemeOverField.rationalPoint x (IsLocalRing.closedPoint k),
    (TopCat.Presheaf.stalkFunctor CommRingCat
        (SchemeOverField.rationalPoint x (IsLocalRing.closedPoint k))).map pullback.hom ≫
        (stalkIsoOfSpecializes
          (SchemeOverField.rationalPoint x (IsLocalRing.closedPoint k))
          (CommRingCat.of (DualNumber k))
          (specializes_refl _)).hom =
      (((TopCat.Sheaf.pushforward CommRingCat f.left.base).obj X'.left.sheaf).presheaf.stalkCongr
        (Inseparable.of_eq hpx.symm)).hom ≫
        TopCat.Presheaf.stalkPushforward CommRingCat f.left.base X'.left.presheaf
          (vartheta (IsLocalRing.closedPoint (DualNumber k))) ≫
        Scheme.stalkClosedPointTo vartheta

/-- The canonical stalk characterization of `IsTangentPullback`. -/
theorem isTangentPullback_iff
    {k : Type u} [Field k] [IsAlgClosed k]
    {X X' : SchemeOverField k} [Algebraic X] [Algebraic X']
    {f : X' ⟶ X}
    {vartheta : Spec (CommRingCat.of (DualNumber k)) ⟶ X'.left}
    {x : SchemeOverField.point k ⟶ X}
    {pullback : (TopCat.Sheaf.pushforward CommRingCat f.left.base).obj X'.left.sheaf ⟶
      pointRingSheaf X.left
        (SchemeOverField.rationalPoint x (IsLocalRing.closedPoint k)) (DualNumber k)} :
    IsTangentPullback X X' f vartheta x pullback ↔
      ∃ hpx : f.left (vartheta (IsLocalRing.closedPoint (DualNumber k))) =
          SchemeOverField.rationalPoint x (IsLocalRing.closedPoint k),
        (TopCat.Presheaf.stalkFunctor CommRingCat
            (SchemeOverField.rationalPoint x (IsLocalRing.closedPoint k))).map pullback.hom ≫
            (stalkIsoOfSpecializes
              (SchemeOverField.rationalPoint x (IsLocalRing.closedPoint k))
              (CommRingCat.of (DualNumber k))
              (specializes_refl _)).hom =
          (((TopCat.Sheaf.pushforward CommRingCat f.left.base).obj X'.left.sheaf).presheaf.stalkCongr
            (Inseparable.of_eq hpx.symm)).hom ≫
            TopCat.Presheaf.stalkPushforward CommRingCat f.left.base X'.left.presheaf
              (vartheta (IsLocalRing.closedPoint (DualNumber k))) ≫
            Scheme.stalkClosedPointTo vartheta := Iff.rfl

/-- The top-open component of a point skyscraper is propositionally the chosen ring. -/
theorem pointRingSheaf_top_eq {R : Type u} [hR : CommRing R] (X : Scheme.{u}) (x : X) :
    CommRingCat.of R =
      (pointRingSheaf X x R).1.obj (Opposite.op (⊤ : Opens X.toTopCat)) := by
  simp [pointRingSheaf, atPoint, skyscraperSheaf, skyscraperPresheaf]

/-- The corresponding additive component after forgetting the ring structure. -/
theorem pointRingSheaf_top_additive_eq {R : Type u} [hR : CommRing R] (X : Scheme.{u}) (x : X) :
    AddCommGrpCat.of R =
      (additiveSheaf (pointRingSheaf X x R)).1.obj
        (Opposite.op (⊤ : Opens X.toTopCat)) := by
  exact congrArg (forget₂ CommRingCat RingCat ⋙ forget₂ RingCat AddCommGrpCat).obj
    (pointRingSheaf_top_eq X x)

/-- The dual-number section represented by an element on the top open of the point skyscraper. -/
noncomputable def dualNumberTopSection
    {k : Type u} [Field k] (X : Scheme.{u}) (x : X) (z : DualNumber k) :
    (additiveSheaf (pointRingSheaf X x (DualNumber k))).1.obj
      (Opposite.op (⊤ : Opens X.toTopCat)) :=
  (eqToHom (@pointRingSheaf_top_additive_eq (DualNumber k)
    TrivSqZeroExt.commRing X x)).hom z

/-- The scalar section represented by an element on the top open of the point skyscraper. -/
noncomputable def scalarTopSection
    {k : Type u} [Field k] (X : Scheme.{u}) (x : X) (a : k) :
    (additiveSheaf (pointRingSheaf X x k)).1.obj
      (Opposite.op (⊤ : Opens X.toTopCat)) :=
  (eqToHom (pointRingSheaf_top_additive_eq X x)).hom a

/-- The top-open dual-number section is the section represented by its coefficient value. -/
theorem dualNumberTopSection_def
    {k : Type u} [Field k] (X : Scheme.{u}) (x : X) (z : DualNumber k) :
    dualNumberTopSection X x z =
      (eqToHom (@pointRingSheaf_top_additive_eq (DualNumber k)
        TrivSqZeroExt.commRing X x)).hom z := rfl

/-- The top-open scalar section is the section represented by its scalar value. -/
theorem scalarTopSection_def
    {k : Type u} [Field k] (X : Scheme.{u}) (x : X) (a : k) :
    scalarTopSection X x a =
      (eqToHom (pointRingSheaf_top_additive_eq X x)).hom a := rfl

end AlgebraicGeometry

end
