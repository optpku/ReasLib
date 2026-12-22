/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Pullbacks
public import ReasLib.AlgebraicGeometry.GroupoidScheme
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Groupoid
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.SchemeRealization
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Separation
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Points
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.FiniteType
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Groupoid.FinitePart
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.PreRelation
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Groupoid.Splitting
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Points.Comparison
public import ReasLib.AlgebraicGeometry.GroupoidScheme.StrongSplitting

/-!
# Residue-field points of the finite-part localization

A scheme point `u` of the object scheme of a groupoid scheme determines the
residue-field object `Spec(κ(u))` over `S`, the equalizer open `Z_u` in the
source fibre, and the classifying morphism of the pair `(u, Z_u)` into the
finite-part object space.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits AlgebraicSpace Opposite TopologicalSpace

noncomputable section

universe u

namespace AlgebraicGeometry.GroupoidScheme

/-- The residue-field scheme `Spec(κ(u))` of an object point, as a scheme over `S`. -/
def residueOver {S : Scheme.{u}} (G : GroupoidScheme S) (u : G.U.left) : Over S :=
  Over.mk (G.U.left.fromSpecResidueField u ≫ G.U.hom)

/-- The structure morphism of `residueOver G u` is `Spec(κ(u)) ⟶ S`. -/
theorem residueOver_hom {S : Scheme.{u}} (G : GroupoidScheme S) (u : G.U.left) :
    (residueOver G u).hom = G.U.left.fromSpecResidueField u ≫ G.U.hom :=
  rfl

/-- Compatibility of `fromSpecResidueField u` with the structure morphisms over `S`. -/
private theorem residueMap_w {S : Scheme.{u}} (G : GroupoidScheme S) (u : G.U.left) :
    G.U.left.fromSpecResidueField u ≫ G.U.hom = (residueOver G u).hom :=
  rfl

/-- The morphism `u : Spec(κ(u)) ⟶ U` as a morphism of algebraic spaces over `S`. -/
def residueMap {S : Scheme.{u}} (G : GroupoidScheme S) (u : G.U.left) :
    ofOver (residueOver G u) ⟶ ofOver G.U :=
  ofOverMap (Over.homMk (G.U.left.fromSpecResidueField u) (by exact residueMap_w G u))

/-- The `|X|` point determined by a `Spec(κ(u))`-valued morphism into `X`. -/
def residueFieldPoint {S : Scheme.{u}} {X : AlgebraicSpace S} (G : GroupoidScheme S)
    (u : G.U.left) (u' : ofOver (residueOver G u) ⟶ X) : Points X :=
  Points.mk
    (FieldValuedPoint.of (Scheme.FieldValuedPoint.residuePoint u).K
      (residueOver G u).hom u')

/-- The morphism of `residueFieldPoint G u u'` is `u'`. -/
theorem residueFieldPoint_hom {S : Scheme.{u}} {X : AlgebraicSpace S}
    (G : GroupoidScheme S) (u : G.U.left) (u' : ofOver (residueOver G u) ⟶ X) :
    (FieldValuedPoint.of (Scheme.FieldValuedPoint.residuePoint u).K
        (residueOver G u).hom u').hom =
      u' :=
  rfl

end AlgebraicGeometry.GroupoidScheme
