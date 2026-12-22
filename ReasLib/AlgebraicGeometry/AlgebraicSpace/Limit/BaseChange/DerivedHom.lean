/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.ScalarExtension.HomDiagram
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Basic
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.SheafificationCoefficients
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.InternalHom
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Coherent
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.FiniteLocallyFree
public import ReasLib.CategoryTheory.ObjectProperty.WeakSerre
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.StructureSheaf.CommRing
public import ReasLib.CategoryTheory.DerivedCategory.CohomologyIn.Basic
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.CellReplacement.Functorial
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.Pullback
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.ChangeOfRings
public import ReasLib.CategoryTheory.Sites.Ringed.Map
public import ReasLib.CategoryTheory.Sites.Topos.ModuleAdjunction
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.TensorScalarExtension
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.SpacesAtlasCharts
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.BaseChange
public import ReasLib.CategoryTheory.Sites.LocallyBijective.Inverse
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Sites.StructureSheaf
public import Mathlib.CategoryTheory.Functor.Derived.LeftDerived
public import ReasLib.CategoryTheory.DerivedCategory.Functor.TotalLeftDerived
public import ReasLib.CategoryTheory.DerivedCategory.Functor.TotalLeftDerived.Composition
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Limit.BaseChange
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Limit.QcqsAffine

/-!
# Hom diagrams for base-changed qcqs affine limits of algebraic spaces

This module constructs the stage and limiting derived pullbacks, together with the
canonical filtered diagram of their Hom types.
-/

public section

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry AlgebraicSpace

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Limit.QcqsAffineLimit

variable {I : Type u} [Preorder I] [Nonempty I] [IsDirected I (· ≤ ·)]
variable {S : Scheme.{u}} {D : OrderDual I ⥤ AlgebraicSpace S}
variable [∀ i, IsQuasiCompact (D.obj i)] [∀ i, IsQuasiSeparated (D.obj i)]
variable [∀ {i i' : I} (h : i ≤ i'), Affine (D.map (homOfLE h))]

/-- The pullback object over `X₀` at a stage of the cofinal tail. -/
private noncomputable abbrev stageOver
    (s : QcqsAffineLimit D) {X₀ : AlgebraicSpace S}
    (x₀ : X₀ ⟶ D.obj (OrderDual.toDual s.base))
    (j : (Over (OrderDual.toDual s.base))ᵒᵖ) : Over X₀ :=
  (Over.post D ⋙ Over.pullback x₀).obj j.unop

/-- The canonical projection from a base-changed stage to `X₀`. -/
private noncomputable abbrev stageProjection
    (s : QcqsAffineLimit D) {X₀ : AlgebraicSpace S}
    (x₀ : X₀ ⟶ D.obj (OrderDual.toDual s.base))
    (j : (Over (OrderDual.toDual s.base))ᵒᵖ) :
    (baseChangeOverDiagram D (OrderDual.toDual s.base) x₀).obj j.unop ⟶ X₀ :=
  (stageOver s x₀ j).hom

/-- The morphism over `X₀` associated to a transition in the opposite cofinal tail. -/
private noncomputable abbrev stageTransition
    (s : QcqsAffineLimit D) {X₀ : AlgebraicSpace S}
    (x₀ : X₀ ⟶ D.obj (OrderDual.toDual s.base))
    {j k : (Over (OrderDual.toDual s.base))ᵒᵖ} (f : j ⟶ k) :
    stageOver s x₀ k ⟶ stageOver s x₀ j :=
  (Over.post D ⋙ Over.pullback x₀).map f.unop

/-- The pullback of the limiting cone point, regarded as an object over `X₀`. -/
private noncomputable abbrev limitOver
    (s : QcqsAffineLimit D) {X₀ : AlgebraicSpace S}
    (x₀ : X₀ ⟶ D.obj (OrderDual.toDual s.base)) : Over X₀ :=
  (Over.pullback x₀).obj
    (Over.mk (s.limitCone.cone.π.app (OrderDual.toDual s.base)))

/-- The canonical projection from the base-changed limit to `X₀`. -/
private noncomputable abbrev limitProjection
    (s : QcqsAffineLimit D) {X₀ : AlgebraicSpace S}
    (x₀ : X₀ ⟶ D.obj (OrderDual.toDual s.base)) :
    (baseChangeOverCone D s.limitCone.cone (OrderDual.toDual s.base) x₀).pt ⟶ X₀ :=
  (limitOver s x₀).hom

/-- The cone morphism over `X₀` from the base-changed limit to a stage. -/
private noncomputable abbrev limitTransition
    (s : QcqsAffineLimit D) {X₀ : AlgebraicSpace S}
    (x₀ : X₀ ⟶ D.obj (OrderDual.toDual s.base))
    (j : (Over (OrderDual.toDual s.base))ᵒᵖ) :
    limitOver s x₀ ⟶ stageOver s x₀ j :=
  ((Over.pullback x₀).mapCone
    ((Over.conePost D (OrderDual.toDual s.base)).obj s.limitCone.cone)).π.app j.unop

end AlgebraicGeometry.AlgebraicSpace.Limit.QcqsAffineLimit
