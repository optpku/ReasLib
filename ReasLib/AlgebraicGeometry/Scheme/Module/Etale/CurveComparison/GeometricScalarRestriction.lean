/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module
public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.FieldModuleDescent
public import
  ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.NoncommPointwiseCompletedAction
public import ReasLib.RepresentationTheory.CompletedGroupRing.Continuous
public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.AmbientSections
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Cohomology
public import ReasLib.AlgebraicGeometry.Scheme.Variety.Curve
public import ReasLib.AlgebraicGeometry.Scheme.FieldExtension.Geometric
public import ReasLib.AlgebraicGeometry.ProjectiveSpace.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.GeometricSections
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Composition.BoundedBelow
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Bounded.RightDerived.Cochain
public import ReasLib.Algebra.Homology.Embedding.Functor
public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.CompletedTensorDerived
public import ReasLib.FieldTheory.Finite.ProfiniteGalois
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact
public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.ModuleRestrictionIso
public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.FieldGeometricAdjunction
public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.EquivariantTopTrace
public import ReasLib.Algebra.Homology.HomologicalComplex.PreservesHomology

/-!
# Restriction of scalars on small étale sheaves

For a ring homomorphism `h : S →+* T`, `GeometricScalarRestriction.sheaves`
takes a sheaf of `T`-modules on a scheme's small étale site to a sheaf of
`S`-modules by restricting scalars along `h` on sections. It is the
postcomposition functor induced by module restriction of scalars when
that functor preserves the sheaf condition.
-/

@[expose] public section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Action.ModuleCat
open AlgebraicGeometry AlgebraicGeometry.Scheme AlgebraicGeometry.SchemeOverField
noncomputable section
universe u

namespace GeometricScalarRestriction
variable {k : Type u} [Field k]
variable {S T : Type (u + 1)} [Ring S] [Ring T] (h : S →+* T)
variable [∀ Y : Scheme.{u}, HasWeakSheafify Y.smallEtaleTopology (ModuleCat.{u + 1} S)]
variable [∀ Y : Scheme.{u}, HasWeakSheafify Y.smallEtaleTopology (ModuleCat.{u + 1} T)]
variable [∀ Y : Scheme.{u}, Y.smallEtaleTopology.HasSheafCompose (ModuleCat.restrictScalars.{u + 1} h)]
variable [∀ {Y Z : Scheme.{u}} (f : Y ⟶ Z) (F : Z.Etaleᵒᵖ ⥤ ModuleCat.{u + 1} S),
  (smallEtalePullback f).op.HasLeftKanExtension F]
variable [∀ {Y Z : Scheme.{u}} (f : Y ⟶ Z) (F : Z.Etaleᵒᵖ ⥤ ModuleCat.{u + 1} T),
  (smallEtalePullback f).op.HasLeftKanExtension F]
variable (P : SchemeOverField k) [CompactSpace P.left] [QuasiSeparatedSpace P.left]

abbrev sheaves (Y : Scheme.{u}) := sheafCompose Y.smallEtaleTopology (ModuleCat.restrictScalars.{u + 1} h)

end GeometricScalarRestriction

namespace GeometricCompletedComposition
variable {k : Type u} [Field k]
variable (R : Type (u + 1)) [Ring R]
variable [∀ {Y Z : Scheme.{u}} (f : Y ⟶ Z) (F : Z.Etaleᵒᵖ ⥤ ModuleCat.{u + 1} R),
  (smallEtalePullback f).op.HasLeftKanExtension F]
variable [∀ Y : Scheme.{u}, HasWeakSheafify Y.smallEtaleTopology (ModuleCat.{u + 1} R)]
variable (P : SchemeOverField k) [CompactSpace P.left] [QuasiSeparatedSpace P.left]

end GeometricCompletedComposition
