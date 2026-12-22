/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Limit.FiniteTypeApproximation
public import ReasLib.RingTheory.DirectLimit.Algebra.Approximation.BaseChange.Core
public import ReasLib.RingTheory.DirectLimit.Algebra.Approximation.Finite
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Coherent
public import Mathlib.CategoryTheory.ObjectProperty.EpiMono
public import Mathlib.CategoryTheory.ObjectProperty.Extensions
public import ReasLib.CategoryTheory.ObjectProperty.Representatives
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Free.Basic
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.FiniteLocallyFree.Rank
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Monoidal.Ringed
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.SheafificationAdjunction
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.TensorUnit
public import ReasLib.CategoryTheory.Monoidal.Invertible
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.FiniteFreeRetract
public import ReasLib.CategoryTheory.Monoidal.Flat
public import ReasLib.CategoryTheory.Monoidal.Invertible.Closed
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.InternalHom
import ReasLib.AlgebraicGeometry.Scheme.Module.FiniteLocallyFree.Affine
import ReasLib.AlgebraicGeometry.Scheme.Module.FiniteLocallyFree.Rank
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.FlatOver
public import ReasLib.AlgebraicGeometry.Scheme.Limit.MorphismBaseChange
public import Mathlib.AlgebraicGeometry.Morphisms.Flat

/-!
# Flat morphisms in finite-type approximation systems

Flat morphisms of finite presentation between the limits of finite-type approximation systems
descend on a sufficiently late common tail, where their stage squares are cartesian.
-/

@[expose] public section

open CategoryTheory Limits AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry

/-- The category of indices in the tail of a preorder above `i₀`, viewed inside the order-dual
index category used by inverse systems. -/
abbrev TailIndexCategory {I : Type u} [Preorder I] (i₀ : I) : Type u :=
  let j : OrderDual I := i₀
  Over j

namespace InverseSystemMorphismOverBase

/-- The flatness and cartesian base-change conditions at and beyond a fixed stage of a morphism
between inverse systems. -/
structure FlatBaseChangeAt
    {I : Type u} [Preorder I] {i₀ i₃ : I}
    {D : OrderDual I ⥤ Scheme.{u}}
    {Xsys Ysys : TailIndexCategory i₀ ⥤ Scheme.{u}}
    {xToBase : Xsys ⟶ tailBaseDiagram D i₀}
    {yToBase : Ysys ⟶ tailBaseDiagram D i₀}
    (hi₀i₃ : i₀ ≤ i₃)
    (xCone : Cone Xsys) (yCone : Cone Ysys)
    (φ : InverseSystemMorphismOverBase D i₀ Xsys Ysys xToBase yToBase)
    (f : xCone.pt ⟶ yCone.pt) : Prop where
  /-- Every morphism at a stage beyond the fixed stage is flat. -/
  flat_stage : ∀ (i : I) (hi₃i : i₃ ≤ i),
    Flat (φ.hom.app (tailObject i (le_trans hi₀i₃ hi₃i)))
  /-- Every later stage is obtained from the fixed stage by the corresponding cartesian square. -/
  stage_isPullback : ∀ (i : I) (hi₃i : i₃ ≤ i),
    IsPullback
      (Xsys.map (Over.homMk (homOfLE hi₃i) :
        tailObject i (le_trans hi₀i₃ hi₃i) ⟶ tailObject i₃ hi₀i₃))
      (φ.hom.app (tailObject i (le_trans hi₀i₃ hi₃i)))
      (φ.hom.app (tailObject i₃ hi₀i₃))
      (Ysys.map (Over.homMk (homOfLE hi₃i) :
        tailObject i (le_trans hi₀i₃ hi₃i) ⟶ tailObject i₃ hi₀i₃))
  /-- The limit square over the fixed stage is cartesian. -/
  limit_isPullback :
    IsPullback
      (xCone.π.app (tailObject i₃ hi₀i₃))
      f
      (φ.hom.app (tailObject i₃ hi₀i₃))
      (yCone.π.app (tailObject i₃ hi₀i₃))

namespace FlatBaseChangeAt

/-- Assemble the flatness and cartesian base-change conditions at a fixed stage. -/
def ofConditions
    {I : Type u} [Preorder I] {i₀ i₃ : I}
    {D : OrderDual I ⥤ Scheme.{u}}
    {Xsys Ysys : TailIndexCategory i₀ ⥤ Scheme.{u}}
    {xToBase : Xsys ⟶ tailBaseDiagram D i₀}
    {yToBase : Ysys ⟶ tailBaseDiagram D i₀}
    (hi₀i₃ : i₀ ≤ i₃)
    (xCone : Cone Xsys) (yCone : Cone Ysys)
    (φ : InverseSystemMorphismOverBase D i₀ Xsys Ysys xToBase yToBase)
    (f : xCone.pt ⟶ yCone.pt)
    (flat_stage : ∀ (i : I) (hi₃i : i₃ ≤ i),
      Flat (φ.hom.app (tailObject i (le_trans hi₀i₃ hi₃i))))
    (stage_isPullback : ∀ (i : I) (hi₃i : i₃ ≤ i),
      IsPullback
        (Xsys.map (Over.homMk (homOfLE hi₃i) :
          tailObject i (le_trans hi₀i₃ hi₃i) ⟶ tailObject i₃ hi₀i₃))
        (φ.hom.app (tailObject i (le_trans hi₀i₃ hi₃i)))
        (φ.hom.app (tailObject i₃ hi₀i₃))
        (Ysys.map (Over.homMk (homOfLE hi₃i) :
          tailObject i (le_trans hi₀i₃ hi₃i) ⟶ tailObject i₃ hi₀i₃)))
    (limit_isPullback :
      IsPullback
        (xCone.π.app (tailObject i₃ hi₀i₃))
        f
        (φ.hom.app (tailObject i₃ hi₀i₃))
        (yCone.π.app (tailObject i₃ hi₀i₃))) :
    FlatBaseChangeAt hi₀i₃ xCone yCone φ f where
  flat_stage := flat_stage
  stage_isPullback := stage_isPullback
  limit_isPullback := limit_isPullback

end FlatBaseChangeAt

end InverseSystemMorphismOverBase

namespace FinitePresentationApproximationLimitSystem

end FinitePresentationApproximationLimitSystem

namespace FiniteTypeApproximationDiagram

end FiniteTypeApproximationDiagram

end AlgebraicGeometry
