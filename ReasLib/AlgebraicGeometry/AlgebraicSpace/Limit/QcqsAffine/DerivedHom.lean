/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.ScalarExtension.HomDiagram
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Limit.QcqsAffine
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

/-!
# Derived Hom diagrams for qcqs affine limits of algebraic spaces

This module constructs the direct stage and limiting derived pullbacks, together with
the canonical filtered diagram of their Hom types.
-/

public section

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry AlgebraicSpace

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Limit.QcqsAffineLimit.DerivedHom

variable {I : Type u} [Preorder I] [Nonempty I] [IsDirected I (· ≤ ·)]
variable {S : Scheme.{u}} {D : OrderDual I ⥤ AlgebraicSpace S}
variable [∀ i, IsQuasiCompact (D.obj i)] [∀ i, IsQuasiSeparated (D.obj i)]
variable [∀ {i i' : I} (h : i ≤ i'), Affine (D.map (homOfLE h))]

/-- The projection from a stage in the cofinal tail to the distinguished base stage. -/
private noncomputable abbrev stageProjection
    (s : AlgebraicSpace.Limit.QcqsAffineLimit D)
    (j : (Over (OrderDual.toDual s.base))ᵒᵖ) :
    D.obj j.unop.left ⟶ D.obj (OrderDual.toDual s.base) :=
  D.map j.unop.hom

/-- The transition morphism associated to a morphism in the opposite cofinal tail. -/
private noncomputable abbrev stageTransition
    (s : AlgebraicSpace.Limit.QcqsAffineLimit D)
    {j k : (Over (OrderDual.toDual s.base))ᵒᵖ} (f : j ⟶ k) :
    D.obj k.unop.left ⟶ D.obj j.unop.left :=
  D.map f.unop.left

/-- The limiting cone projection to the distinguished base stage. -/
private noncomputable abbrev limitProjection
    (s : AlgebraicSpace.Limit.QcqsAffineLimit D) :
    s.limitCone.cone.pt ⟶ D.obj (OrderDual.toDual s.base) :=
  s.limitCone.cone.π.app (OrderDual.toDual s.base)

end AlgebraicGeometry.AlgebraicSpace.Limit.QcqsAffineLimit.DerivedHom
