/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.AlgebraicGeometry.AlgClosed.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.Topology.Sheaves.Abelian
public import ReasLib.Algebra.Category.Ring.Sheaf.Additive
public import ReasLib.Algebra.Category.Ring.Sheaf.Units
public import ReasLib.AlgebraicGeometry.RingedSpace.Skyscraper
public import ReasLib.AlgebraicGeometry.Scheme.Algebraic
public import ReasLib.AlgebraicGeometry.Scheme.OverField
public import ReasLib.AlgebraicGeometry.Scheme.OverField.Point

/-!
# Gluing points

Evaluation maps and exactness for identifying two rational points of an algebraic scheme.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopCat TopologicalSpace
open TopCat.Sheaf
open TopCat.Sheaf.Skyscraper
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry

/-- The commutative-ring skyscraper sheaf at a point of a scheme. -/
noncomputable abbrev pointRingSheaf (X : Scheme.{u}) (x : X)
    (k : Type u) [CommRing k] : TopCat.Sheaf CommRingCat.{u} X.toTopCat :=
  atPoint x (CommRingCat.of k)

/-- The ordinary `Spec k`-valued point represented by a morphism from the chosen terminal scheme over `k`. -/
noncomputable abbrev SchemeOverField.rationalPoint {k : Type u} [Field k]
    {X : SchemeOverField k} (p : SchemeOverField.point k ⟶ X) :
    Spec (CommRingCat.of k) ⟶ X.left :=
  ((SchemeOverField.pointIsTerminal k).from
    (Over.mk (𝟙 (Spec (CommRingCat.of k))) : SchemeOverField k) ≫ p).left

/-- The structure-sheaf map `𝒰_X ⟶ f_*𝒰_Y`, viewed as a map of additive sheaves. -/
noncomputable abbrev additiveStructureMap {X Y : Scheme.{u}} (f : Y ⟶ X) :
    additiveSheaf X.sheaf ⟶
      additiveSheaf ((TopCat.Sheaf.pushforward CommRingCat f.base).obj Y.sheaf) :=
  additiveSheafMap (RingedSpace.Hom.commRingSheafPushforwardMap f.toShHom)

/-- A morphism from a pushforward structure sheaf is evaluation at a rational point above the support. -/
def IsEvaluationAt {k : Type u} [Field k]
    {X Y : Scheme.{u}} (f : Y ⟶ X) (p : Spec (CommRingCat.of k) ⟶ Y)
    (x : X)
    (eval : (TopCat.Sheaf.pushforward CommRingCat f.base).obj Y.sheaf ⟶
      TopCat.Sheaf.Skyscraper.atPoint x (CommRingCat.of k)) : Prop :=
  ∃ hpx : f (p (IsLocalRing.closedPoint k)) = x,
    (TopCat.Presheaf.stalkFunctor CommRingCat x).map eval.hom ≫
        (stalkIsoOfSpecializes x (CommRingCat.of k)
          (specializes_refl x)).hom =
      (((TopCat.Sheaf.pushforward CommRingCat f.base).obj Y.sheaf).presheaf.stalkCongr
        (Inseparable.of_eq hpx.symm)).hom ≫
          Y.presheaf.stalkPushforward CommRingCat f.base
            (p (IsLocalRing.closedPoint k)) ≫
          Scheme.stalkClosedPointTo p

end AlgebraicGeometry
