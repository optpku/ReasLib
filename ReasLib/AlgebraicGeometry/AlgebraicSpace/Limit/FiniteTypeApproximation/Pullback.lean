/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.FinitePresentation
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.Flat
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Limit.FiniteTypeApproximation
import Mathlib.Tactic.CrossRefAttribute

/-!
# Fibre-product comparisons of finite-type approximation systems

A cartesian square of quasi-separated finite-type algebraic spaces over a
directed affine limit, each presented by a finite-type approximation system,
has an eventually commutative stagewise square whose comparison into the
stagewise fibre product is a closed immersion, and is eventually an
isomorphism when the remaining two morphisms are flat of finite presentation.
-/

@[expose] public section

open CategoryTheory Limits AlgebraicGeometry AlgebraicSpace

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

namespace InverseSystemMorphismOverBase

/-- The comparison `(q_j, p_j)` from a stage of the source system into the
stagewise fibre product of the remaining three systems. -/
def pullbackComparison
    {I : Type u} [Preorder I] {i₀ : I} {S : Scheme.{u}}
    {D : OrderDual I ⥤ AlgebraicSpace S}
    {X1sys X2sys X3sys X4sys : Over (OrderDual.toDual i₀) ⥤ AlgebraicSpace S}
    {x1ToBase : X1sys ⟶ tailBaseDiagram D i₀}
    {x2ToBase : X2sys ⟶ tailBaseDiagram D i₀}
    {x3ToBase : X3sys ⟶ tailBaseDiagram D i₀}
    {x4ToBase : X4sys ⟶ tailBaseDiagram D i₀}
    (φp : InverseSystemMorphismOverBase D i₀ X1sys X3sys x1ToBase x3ToBase)
    (φq : InverseSystemMorphismOverBase D i₀ X1sys X2sys x1ToBase x2ToBase)
    (φa : InverseSystemMorphismOverBase D i₀ X3sys X4sys x3ToBase x4ToBase)
    (φb : InverseSystemMorphismOverBase D i₀ X2sys X4sys x2ToBase x4ToBase)
    (j : Over (OrderDual.toDual i₀))
    (hcomm : φp.hom.app j ≫ φa.hom.app j = φq.hom.app j ≫ φb.hom.app j) :
    X1sys.obj j ⟶ pullback (φb.hom.app j) (φa.hom.app j) :=
  pullback.lift (φq.hom.app j) (φp.hom.app j) hcomm.symm

/-- Eventual commutativity of a square of inverse-system morphisms, together with
the closed-immersion property of the comparison into the stagewise fibre
product. -/
structure PullbackClosedImmersionAt
    {I : Type u} [Preorder I] {i₀ i₉ : I} {S : Scheme.{u}}
    {D : OrderDual I ⥤ AlgebraicSpace S}
    {X1sys X2sys X3sys X4sys : Over (OrderDual.toDual i₀) ⥤ AlgebraicSpace S}
    {x1ToBase : X1sys ⟶ tailBaseDiagram D i₀}
    {x2ToBase : X2sys ⟶ tailBaseDiagram D i₀}
    {x3ToBase : X3sys ⟶ tailBaseDiagram D i₀}
    {x4ToBase : X4sys ⟶ tailBaseDiagram D i₀}
    (hi₀i₉ : i₀ ≤ i₉)
    (φp : InverseSystemMorphismOverBase D i₀ X1sys X3sys x1ToBase x3ToBase)
    (φq : InverseSystemMorphismOverBase D i₀ X1sys X2sys x1ToBase x2ToBase)
    (φa : InverseSystemMorphismOverBase D i₀ X3sys X4sys x3ToBase x4ToBase)
    (φb : InverseSystemMorphismOverBase D i₀ X2sys X4sys x2ToBase x4ToBase) : Prop where
  /-- The stage square commutes at and beyond the fixed stage. -/
  comm_stage : ∀ (i : I) (hi₉i : i₉ ≤ i),
    φp.hom.app (tailObject i (le_trans hi₀i₉ hi₉i)) ≫
      φa.hom.app (tailObject i (le_trans hi₀i₉ hi₉i)) =
    φq.hom.app (tailObject i (le_trans hi₀i₉ hi₉i)) ≫
      φb.hom.app (tailObject i (le_trans hi₀i₉ hi₉i))
  /-- The comparison into the stagewise fibre product is a closed immersion at
  and beyond the fixed stage. -/
  closedImmersion_stage : ∀ (i : I) (hi₉i : i₉ ≤ i),
    IsClosedImmersion
      (pullbackComparison φp φq φa φb (tailObject i (le_trans hi₀i₉ hi₉i))
        (comm_stage i hi₉i))

namespace PullbackClosedImmersionAt

/-- Assemble eventual commutativity and the closed-immersion comparison at a
fixed stage. -/
def ofConditions
    {I : Type u} [Preorder I] {i₀ i₉ : I} {S : Scheme.{u}}
    {D : OrderDual I ⥤ AlgebraicSpace S}
    {X1sys X2sys X3sys X4sys : Over (OrderDual.toDual i₀) ⥤ AlgebraicSpace S}
    {x1ToBase : X1sys ⟶ tailBaseDiagram D i₀}
    {x2ToBase : X2sys ⟶ tailBaseDiagram D i₀}
    {x3ToBase : X3sys ⟶ tailBaseDiagram D i₀}
    {x4ToBase : X4sys ⟶ tailBaseDiagram D i₀}
    (hi₀i₉ : i₀ ≤ i₉)
    (φp : InverseSystemMorphismOverBase D i₀ X1sys X3sys x1ToBase x3ToBase)
    (φq : InverseSystemMorphismOverBase D i₀ X1sys X2sys x1ToBase x2ToBase)
    (φa : InverseSystemMorphismOverBase D i₀ X3sys X4sys x3ToBase x4ToBase)
    (φb : InverseSystemMorphismOverBase D i₀ X2sys X4sys x2ToBase x4ToBase)
    (comm_stage : ∀ (i : I) (hi₉i : i₉ ≤ i),
      φp.hom.app (tailObject i (le_trans hi₀i₉ hi₉i)) ≫
        φa.hom.app (tailObject i (le_trans hi₀i₉ hi₉i)) =
      φq.hom.app (tailObject i (le_trans hi₀i₉ hi₉i)) ≫
        φb.hom.app (tailObject i (le_trans hi₀i₉ hi₉i)))
    (closedImmersion_stage : ∀ (i : I) (hi₉i : i₉ ≤ i),
      IsClosedImmersion
        (pullbackComparison φp φq φa φb (tailObject i (le_trans hi₀i₉ hi₉i))
          (comm_stage i hi₉i))) :
    PullbackClosedImmersionAt hi₀i₉ φp φq φa φb where
  comm_stage := comm_stage
  closedImmersion_stage := closedImmersion_stage

end PullbackClosedImmersionAt

end InverseSystemMorphismOverBase

namespace FiniteTypeApproximationLimitSystem

end FiniteTypeApproximationLimitSystem

end AlgebraicGeometry.AlgebraicSpace
