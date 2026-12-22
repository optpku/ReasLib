/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.CommSq
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
public import Mathlib.Data.List.TFAE
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import ReasLib.Algebra.Category.ModuleCat.Tor.Independence
public import Mathlib.Algebra.Category.Ring.FilteredColimits
public import Mathlib.Algebra.Category.Ring.Colimits
public import Mathlib.CategoryTheory.Sites.Point.Basic
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.Stalk
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.GeometricPoint.SmallEtaleFiber
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.AtlasCharts
public import Mathlib.AlgebraicGeometry.Sites.EtalePoint
public import ReasLib.CategoryTheory.Sites.Point.Construction
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Basic
public import ReasLib.Algebra.Category.Ring.Sheaf
public import ReasLib.CategoryTheory.Sites.Ringed.Map
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Sites.StructureSheaf
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.TensorScalarExtension
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.SpacesAtlasCharts
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.BaseChange
public import ReasLib.CategoryTheory.Sites.LocallyBijective.Inverse
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.ChangeOfRings
public import ReasLib.CategoryTheory.Sites.Topos.ModuleAdjunction
public import ReasLib.AlgebraicGeometry.Scheme.TorIndependence
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.FunctorOfPoints
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Points
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Pullback
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Etale

/-!
# Étale test diagrams for Tor independence

Tor independence of algebraic spaces over a common base is tested on commutative
diagrams with étale vertical arrows, including étale-surjective covers and
representable scheme atlases.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

namespace TorIndependentOver

/-- A commutative diagram of algebraic spaces `U ⟶ W ⟵ V` over `X ⟶ B ⟵ Y` whose
vertical arrows `U ⟶ X`, `W ⟶ B`, and `V ⟶ Y` are étale. -/
structure EtaleDiagram {S : Scheme.{u}} {B : AlgebraicSpace S} (X Y : Over B) where
  /-- The algebraic space `U` mapping to `X` and `W`. -/
  U : AlgebraicSpace S
  /-- The algebraic space `V` mapping to `Y` and `W`. -/
  V : AlgebraicSpace S
  /-- The algebraic space `W` mapping to `B`. -/
  W : AlgebraicSpace S
  /-- The vertical morphism `U ⟶ X`. -/
  toX : U ⟶ X.left
  /-- The vertical morphism `V ⟶ Y`. -/
  toY : V ⟶ Y.left
  /-- The vertical morphism `W ⟶ B`. -/
  toB : W ⟶ B
  /-- The horizontal morphism `U ⟶ W`. -/
  fst : U ⟶ W
  /-- The horizontal morphism `V ⟶ W`. -/
  snd : V ⟶ W
  /-- The left square commutes. -/
  sqX : CommSq toX fst X.hom toB
  /-- The right square commutes. -/
  sqY : CommSq toY snd Y.hom toB
  /-- The morphism `U ⟶ X` is étale. -/
  etale_toX : Etale toX
  /-- The morphism `V ⟶ Y` is étale. -/
  etale_toY : Etale toY
  /-- The morphism `W ⟶ B` is étale. -/
  etale_toB : Etale toB

namespace EtaleDiagram

variable {S : Scheme.{u}} {B : AlgebraicSpace S} {X Y : Over B}

/-- The induced morphism `U ⟶ X ×_B W` from the left commutative square. -/
def liftX (D : EtaleDiagram X Y) : D.U ⟶ pullback X.hom D.toB :=
  pullback.lift D.toX D.fst D.sqX.w

/-- The induced morphism `V ⟶ Y ×_B W` from the right commutative square. -/
def liftY (D : EtaleDiagram X Y) : D.V ⟶ pullback Y.hom D.toB :=
  pullback.lift D.toY D.snd D.sqY.w

/-- `liftX` recovers the vertical arrow `U ⟶ X`. -/
theorem liftX_fst (D : EtaleDiagram X Y) :
    D.liftX ≫ pullback.fst X.hom D.toB = D.toX := by
  exact pullback.lift_fst D.toX D.fst D.sqX.w

/-- `liftX` recovers the horizontal arrow `U ⟶ W`. -/
theorem liftX_snd (D : EtaleDiagram X Y) :
    D.liftX ≫ pullback.snd X.hom D.toB = D.fst := by
  exact pullback.lift_snd D.toX D.fst D.sqX.w

/-- `liftY` recovers the vertical arrow `V ⟶ Y`. -/
theorem liftY_fst (D : EtaleDiagram X Y) :
    D.liftY ≫ pullback.fst Y.hom D.toB = D.toY := by
  exact pullback.lift_fst D.toY D.snd D.sqY.w

/-- `liftY` recovers the horizontal arrow `V ⟶ W`. -/
theorem liftY_snd (D : EtaleDiagram X Y) :
    D.liftY ≫ pullback.snd Y.hom D.toB = D.snd := by
  exact pullback.lift_snd D.toY D.snd D.sqY.w

/-- `liftX` is the universal map `U ⟶ X ×_B W` induced by the left square. -/
theorem liftX_eq (D : EtaleDiagram X Y) :
    D.liftX = pullback.lift D.toX D.fst D.sqX.w :=
  rfl

/-- `liftY` is the universal map `V ⟶ Y ×_B W` induced by the right square. -/
theorem liftY_eq (D : EtaleDiagram X Y) :
    D.liftY = pullback.lift D.toY D.snd D.sqY.w :=
  rfl

end EtaleDiagram

variable {S : Scheme.{u}} {B : AlgebraicSpace S}

namespace forallEtale

end forallEtale

/-- A commutative diagram as in `EtaleDiagram`, with `U`, `V`, and `W` schemes over
`S`. -/
structure SchemeEtaleDiagram (X Y : Over B) where
  /-- The scheme `U` over `S`. -/
  U : Over S
  /-- The scheme `V` over `S`. -/
  V : Over S
  /-- The scheme `W` over `S`. -/
  W : Over S
  /-- The vertical morphism `U ⟶ X` of algebraic spaces. -/
  toX : ofOver U ⟶ X.left
  /-- The vertical morphism `V ⟶ Y` of algebraic spaces. -/
  toY : ofOver V ⟶ Y.left
  /-- The vertical morphism `W ⟶ B` of algebraic spaces. -/
  toB : ofOver W ⟶ B
  /-- The horizontal morphism `U ⟶ W` of schemes over `S`. -/
  fst : U ⟶ W
  /-- The horizontal morphism `V ⟶ W` of schemes over `S`. -/
  snd : V ⟶ W
  /-- The left square commutes after applying `ofOverMap`. -/
  sqX : CommSq toX (ofOverMap fst) X.hom toB
  /-- The right square commutes after applying `ofOverMap`. -/
  sqY : CommSq toY (ofOverMap snd) Y.hom toB
  /-- The morphism `U ⟶ X` is étale. -/
  etale_toX : Etale toX
  /-- The morphism `V ⟶ Y` is étale. -/
  etale_toY : Etale toY
  /-- The morphism `W ⟶ B` is étale. -/
  etale_toB : Etale toB

namespace SchemeEtaleDiagram

variable {S : Scheme.{u}} {B : AlgebraicSpace S} {X Y : Over B}

/-- The algebraic-space diagram obtained by viewing the schemes as algebraic spaces. -/
def toEtaleDiagram (D : SchemeEtaleDiagram X Y) : EtaleDiagram X Y where
  U := ofOver D.U
  V := ofOver D.V
  W := ofOver D.W
  toX := D.toX
  toY := D.toY
  toB := D.toB
  fst := ofOverMap D.fst
  snd := ofOverMap D.snd
  sqX := D.sqX
  sqY := D.sqY
  etale_toX := D.etale_toX
  etale_toY := D.etale_toY
  etale_toB := D.etale_toB

/-- `toEtaleDiagram` views the schemes `U`, `V`, `W` as algebraic spaces via `ofOver`. -/
theorem toEtaleDiagram_spec (D : SchemeEtaleDiagram X Y) :
    D.toEtaleDiagram.U = ofOver D.U ∧ D.toEtaleDiagram.V = ofOver D.V ∧
      D.toEtaleDiagram.W = ofOver D.W :=
  ⟨rfl, rfl, rfl⟩

/-- The schemes `U` and `V` are Tor independent over `W` in the sense of
`Scheme.TorIndependentOver`. -/
def schemeTorIndependent (D : SchemeEtaleDiagram X Y) : Prop :=
  Scheme.TorIndependentOver (Over.mk D.fst.left) (Over.mk D.snd.left)

/-- `schemeTorIndependent` is scheme-level Tor independence of `U` and `V` over `W`. -/
theorem schemeTorIndependent_iff (D : SchemeEtaleDiagram X Y) :
    D.schemeTorIndependent ↔
      Scheme.TorIndependentOver (Over.mk D.fst.left) (Over.mk D.snd.left) :=
  Iff.rfl

end SchemeEtaleDiagram

end TorIndependentOver

end AlgebraicGeometry.AlgebraicSpace
