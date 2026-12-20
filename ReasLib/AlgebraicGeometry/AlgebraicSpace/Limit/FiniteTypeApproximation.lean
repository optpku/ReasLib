/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.Category.Preorder
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Limit.BaseChange
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Limit.FiniteTypeApproximation.SchemeTheoreticImage

/-!
# Finite-type approximation morphisms of algebraic spaces

This module provides tail restrictions, morphisms over a base, and finite-type
approximation limit systems for algebraic spaces.
-/

@[expose] public section

open CategoryTheory Limits AlgebraicGeometry AlgebraicSpace

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

/-- The base inverse system restricted to stages `j ≥ i0`. -/
abbrev tailBaseDiagram {I : Type u} [Preorder I] {S : Scheme.{u}}
    (D : OrderDual I ⥤ AlgebraicSpace S) (i0 : I) :
    Over (OrderDual.toDual i0) ⥤ AlgebraicSpace S :=
  Over.forget (OrderDual.toDual i0) ⋙ D

/-- The object of the tail category represented by a stage `j ≥ i0`. -/
abbrev tailObject {I : Type u} [Preorder I] {i0 : I} (j : I) (h : i0 ≤ j) :
    Over (OrderDual.toDual i0) :=
  Over.mk (homOfLE h : OrderDual.toDual j ⟶ OrderDual.toDual i0)

/-- Restrict an inverse system starting at `i` to a later tail starting at `i0`. -/
abbrev restrictTail {I : Type u} [Preorder I] {S : Scheme.{u}}
    {i i0 : I} (h : i ≤ i0)
    (Xsys : Over (OrderDual.toDual i) ⥤ AlgebraicSpace S) :
    Over (OrderDual.toDual i0) ⥤ AlgebraicSpace S :=
  Over.map (homOfLE h : OrderDual.toDual i0 ⟶ OrderDual.toDual i) ⋙ Xsys

/-- Restrict the structural map from an inverse system to the base system to a later tail. -/
abbrev restrictTailToBase {I : Type u} [Preorder I] {S : Scheme.{u}}
    (D : OrderDual I ⥤ AlgebraicSpace S) {i i0 : I} (h : i ≤ i0)
    {Xsys : Over (OrderDual.toDual i) ⥤ AlgebraicSpace S}
    (xToBase : Xsys ⟶ tailBaseDiagram D i) :
    restrictTail h Xsys ⟶ tailBaseDiagram D i0 :=
  Functor.whiskerLeft
    (Over.map (homOfLE h : OrderDual.toDual i0 ⟶ OrderDual.toDual i)) xToBase

/-- The natural transformation from a stagewise fibre-product diagram
`T ×_{B_{i0}} B_j` to the tail of the base diagram, with components the first
projections. -/
def baseChangeOverToTail {I : Type u} [Preorder I] {S : Scheme.{u}}
    (D : OrderDual I ⥤ AlgebraicSpace S) (i0 : I) {T : AlgebraicSpace S}
    (t : T ⟶ D.obj (OrderDual.toDual i0)) :
    baseChangeOverDiagram D (OrderDual.toDual i0) t ⟶ tailBaseDiagram D i0 where
  app j := pullback.fst (D.map j.hom) t
  naturality := by
    intro j j' f
    exact pullback.lift_fst _ _ _

/-- A morphism of inverse systems over the same tail of the base system. -/
abbrev InverseSystemMorphismOverBase {I : Type u} [Preorder I] {S : Scheme.{u}}
    (D : OrderDual I ⥤ AlgebraicSpace S) (i0 : I)
    (Xsys Ysys : Over (OrderDual.toDual i0) ⥤ AlgebraicSpace S)
    (xToBase : Xsys ⟶ tailBaseDiagram D i0)
    (yToBase : Ysys ⟶ tailBaseDiagram D i0) :=
  (Over.mk xToBase : Over (tailBaseDiagram D i0)) ⟶ Over.mk yToBase

namespace InverseSystemMorphismOverBase

/-- The underlying natural transformation of a morphism of inverse systems over a base. -/
abbrev hom {I : Type u} [Preorder I] {S : Scheme.{u}}
    {D : OrderDual I ⥤ AlgebraicSpace S} {i0 : I}
    {Xsys Ysys : Over (OrderDual.toDual i0) ⥤ AlgebraicSpace S}
    {xToBase : Xsys ⟶ tailBaseDiagram D i0}
    {yToBase : Ysys ⟶ tailBaseDiagram D i0}
    (φ : InverseSystemMorphismOverBase D i0 Xsys Ysys xToBase yToBase) :
    Xsys ⟶ Ysys :=
  φ.left

/-- The identity morphism of an inverse system over a base. -/
def id {I : Type u} [Preorder I] {S : Scheme.{u}}
    {D : OrderDual I ⥤ AlgebraicSpace S} {i0 : I}
    {Xsys : Over (OrderDual.toDual i0) ⥤ AlgebraicSpace S}
    {xToBase : Xsys ⟶ tailBaseDiagram D i0} :
    InverseSystemMorphismOverBase D i0 Xsys Xsys xToBase xToBase :=
  𝟙 (Over.mk xToBase)

/-- Composition of morphisms of inverse systems over a common base. -/
def comp {I : Type u} [Preorder I] {S : Scheme.{u}}
    {D : OrderDual I ⥤ AlgebraicSpace S} {i0 : I}
    {Xsys Ysys Zsys : Over (OrderDual.toDual i0) ⥤ AlgebraicSpace S}
    {xToBase : Xsys ⟶ tailBaseDiagram D i0}
    {yToBase : Ysys ⟶ tailBaseDiagram D i0}
    {zToBase : Zsys ⟶ tailBaseDiagram D i0}
    (φ : InverseSystemMorphismOverBase D i0 Xsys Ysys xToBase yToBase)
    (ψ : InverseSystemMorphismOverBase D i0 Ysys Zsys yToBase zToBase) :
    InverseSystemMorphismOverBase D i0 Xsys Zsys xToBase zToBase :=
  φ ≫ ψ

/-- A morphism of inverse systems induces the specified morphism on the limit cones. -/
def IsLimitMorphism {I : Type u} [Preorder I] {S : Scheme.{u}}
    {D : OrderDual I ⥤ AlgebraicSpace S} {i0 : I}
    {Xsys Ysys : Over (OrderDual.toDual i0) ⥤ AlgebraicSpace S}
    {xToBase : Xsys ⟶ tailBaseDiagram D i0}
    {yToBase : Ysys ⟶ tailBaseDiagram D i0}
    (φ : InverseSystemMorphismOverBase D i0 Xsys Ysys xToBase yToBase)
    (xCone : Cone Xsys) (yCone : Cone Ysys) (f : xCone.pt ⟶ yCone.pt) : Prop :=
  ∀ j : Over (OrderDual.toDual i0),
    f ≫ yCone.π.app j = xCone.π.app j ≫ φ.hom.app j

end InverseSystemMorphismOverBase

/-- A finite-type approximation system whose cone is the limit, with each stage the
scheme-theoretic image in the associated base-change system. -/
structure FiniteTypeApproximationLimitSystem {I : Type u} [Preorder I]
    {S : Scheme.{u}} (D : OrderDual I ⥤ AlgebraicSpace S) (c : Cone D) (i : I)
    (Xsys : Over (OrderDual.toDual i) ⥤ AlgebraicSpace S) (xCone : Cone Xsys)
    (toS : xCone.pt ⟶ c.pt) where
  /-- The finite-type approximation diagram at the initial stage. -/
  approximation : FiniteTypeApproximationDiagram toS (c.π.app i)
  /-- The structural morphism of the approximation diagram is of finite type. -/
  finiteType_toBi : FiniteType approximation.toBi
  /-- The induced morphism to the limiting base change is a closed immersion. -/
  closedImmersion_toLimitBaseChange :
    IsClosedImmersion (pullback.lift toS approximation.toW approximation.comm.w.symm)
  /-- The stage system maps into the stagewise base-change system. -/
  toImage : Xsys ⟶
    baseChangeOverDiagram D (OrderDual.toDual i) approximation.toBi
  /-- Each stage is the scheme-theoretic image of the source in the corresponding
  base change. -/
  image : ∀ j : Over (OrderDual.toDual i),
    IsSchemeTheoreticImage
      ((approximation.baseChangeCone D c).π.app j) (xCone.π.app j) (toImage.app j)
  /-- The cone with vertex the source is the limit cone for the approximation system. -/
  isLimit : IsLimit xCone

namespace FiniteTypeApproximationLimitSystem

/-- Construct a limiting finite-type approximation system from its approximation diagram,
closed-immersion and scheme-theoretic-image data, and limiting cone. -/
def ofDiagram {I : Type u} [Preorder I] {S : Scheme.{u}}
    (D : OrderDual I ⥤ AlgebraicSpace S) (c : Cone D) (i : I)
    (Xsys : Over (OrderDual.toDual i) ⥤ AlgebraicSpace S) (xCone : Cone Xsys)
    (toS : xCone.pt ⟶ c.pt)
    (approximation : FiniteTypeApproximationDiagram toS (c.π.app i))
    (finiteType_toBi : FiniteType approximation.toBi)
    (closedImmersion_toLimitBaseChange :
      IsClosedImmersion (pullback.lift toS approximation.toW approximation.comm.w.symm))
    (toImage : Xsys ⟶
      baseChangeOverDiagram D (OrderDual.toDual i) approximation.toBi)
    (image : ∀ j : Over (OrderDual.toDual i),
      IsSchemeTheoreticImage
        ((approximation.baseChangeCone D c).π.app j) (xCone.π.app j) (toImage.app j))
    (isLimit : IsLimit xCone) :
    FiniteTypeApproximationLimitSystem D c i Xsys xCone toS where
  approximation := approximation
  finiteType_toBi := finiteType_toBi
  closedImmersion_toLimitBaseChange := closedImmersion_toLimitBaseChange
  toImage := toImage
  image := image
  isLimit := isLimit

/-- The structural morphism from the image system to the tail of the base diagram. -/
def toBase {I : Type u} [Preorder I] {S : Scheme.{u}}
    {D : OrderDual I ⥤ AlgebraicSpace S} {c : Cone D} {i : I}
    {Xsys : Over (OrderDual.toDual i) ⥤ AlgebraicSpace S} {xCone : Cone Xsys}
    {toS : xCone.pt ⟶ c.pt}
    (sys : FiniteTypeApproximationLimitSystem D c i Xsys xCone toS) :
    Xsys ⟶ tailBaseDiagram D i :=
  sys.toImage ≫ baseChangeOverToTail D i sys.approximation.toBi

/-- The cone projections commute with the canonical structural map of the
scheme-theoretic-image system to the base. -/
theorem cone_toBase {I : Type u} [Preorder I] {S : Scheme.{u}}
    {D : OrderDual I ⥤ AlgebraicSpace S} {c : Cone D} {i : I}
    {Xsys : Over (OrderDual.toDual i) ⥤ AlgebraicSpace S} {xCone : Cone Xsys}
    {toS : xCone.pt ⟶ c.pt}
    (sys : FiniteTypeApproximationLimitSystem D c i Xsys xCone toS)
    (j : Over (OrderDual.toDual i)) :
    xCone.π.app j ≫ sys.toBase.app j = toS ≫ c.π.app j.left := by
  let toLimit := pullback.lift toS sys.approximation.toW sys.approximation.comm.w.symm
  let stage := (baseChangeOverCone D c (OrderDual.toDual i) sys.approximation.toBi).π.app j
  let stageFst := pullback.fst (D.map j.hom) sys.approximation.toBi
  let limitFst := pullback.fst (c.π.app i) sys.approximation.toBi
  have hstage : stage ≫ stageFst = limitFst ≫ c.π.app j.left :=
    pullback.lift_fst (limitFst ≫ c.π.app j.left) _ _
  have hlimit : toLimit ≫ limitFst = toS :=
    pullback.lift_fst toS sys.approximation.toW sys.approximation.comm.w.symm
  calc
    xCone.π.app j ≫ sys.toBase.app j = (xCone.π.app j ≫ sys.toImage.app j) ≫ stageFst :=
      (Category.assoc (xCone.π.app j) (sys.toImage.app j) stageFst).symm
    _ = (toLimit ≫ stage) ≫ stageFst :=
      congrArg (fun f => f ≫ stageFst) (sys.image j).fac
    _ = toLimit ≫ (stage ≫ stageFst) := Category.assoc _ _ _
    _ = toLimit ≫ (limitFst ≫ c.π.app j.left) :=
      congrArg (fun f => toLimit ≫ f) hstage
    _ = (toLimit ≫ limitFst) ≫ c.π.app j.left := (Category.assoc _ _ _).symm
    _ = toS ≫ c.π.app j.left := congrArg (fun f => f ≫ c.π.app j.left) hlimit

end FiniteTypeApproximationLimitSystem

namespace InverseSystemMorphismOverBase

end InverseSystemMorphismOverBase

end AlgebraicGeometry.AlgebraicSpace
