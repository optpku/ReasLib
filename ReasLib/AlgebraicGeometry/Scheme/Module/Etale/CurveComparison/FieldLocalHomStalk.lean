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
public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.NoncommLocalHom
public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.LinearHomStalk

/-!
# The geometric point for local Hom over a field

The canonical point used in étale descent over a field is given by the spectrum
of its algebraic closure mapping to the spectrum of the field. This module
bundles it as a `GeometricPoint` for the local Hom stalk comparison with a
central coefficient map to a possibly noncommutative ring.
-/

@[expose] public section
open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry AlgebraicGeometry.Scheme
noncomputable section
universe u

namespace FieldLocalHomStalk
variable (k : Type u) [Field k]
variable {A R : Type (u + 1)} [CommRing A] [Ring R]
variable (h : A →+* R) (hc : ∀ (a : A) (r : R), h a * r = r * h a)
variable [(Spec (CommRingCat.of k)).smallEtaleTopology.HasSheafCompose (NoncommLocalHom.modules h)]
variable [(Spec (CommRingCat.of k)).smallEtaleTopology.HasSheafCompose
  (ModuleCat.restrictScalars (NoncommLocalHom.opScalarHom h hc))]
variable (F : Sheaf (Spec (CommRingCat.of k)).smallEtaleTopology (ModuleCat.{u + 1} R))
variable (J : Sheaf (Spec (CommRingCat.of k)).smallEtaleTopology (ModuleCat.{u + 1} A))

/-- The same canonical field point, now bundled as a scheme geometric point. -/
def geometricPoint : GeometricPoint (Spec (CommRingCat.of k)) :=
  GeometricPoint.of (AlgebraicClosure k) (FieldModuleDescent.pointHom k)

end FieldLocalHomStalk
