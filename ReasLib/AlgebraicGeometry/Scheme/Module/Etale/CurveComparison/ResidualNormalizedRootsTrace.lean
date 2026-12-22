/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module
public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.ResidualGeometricSiteComparison
public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.FiniteDualStalkComparison
public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.ExactLeftComposition
public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.GeometricCompactSupportBaseChange
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.SchemeTheoreticImage.Reduced
public import ReasLib.AlgebraicGeometry.Scheme.IdealSheafData.Noetherian
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.UniversalHomeomorphism
public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.Twist.DegreeOpenSections
public import ReasLib.Algebra.DirectSum.InternalGrading
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Graded.Reindex
public import ReasLib.CategoryTheory.GradedObject.Monoid
public import Mathlib.CategoryTheory.RepresentedBy
public import Mathlib.AlgebraicGeometry.Sites.Representability
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.QuasiSeparated.LocallyOfFiniteType
public import ReasLib.AlgebraicGeometry.Scheme.Normal.Nagata.Basic
public import ReasLib.AlgebraicGeometry.Scheme.GenericPoints.FiniteComponents
public import ReasLib.AlgebraicGeometry.Scheme.GenericPoints.Normalization
public import ReasLib.AlgebraicGeometry.Scheme.Normal
public import ReasLib.AlgebraicGeometry.Scheme.Variety.Curve.ClosedPoint
public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.EquivariantTopTrace
public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.NoncommGeometricCochainPullback
public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.FieldGeometricAdjunction
public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.SpecifiedDerivedRepresentative

/-!
# Cohomological placement for the normalized roots trace

`ResidualNormalizedRootsTrace.positiveTwo` embeds the nonnegative cochain
shape into itself by sending degree `i` to `i + 2`. The embedding preserves
and reflects the successor relation, so extension along it places an
injective resolution in degrees two and above.

The coefficient ring for the sheaf of `n`th roots of unity is
`ActualRootsModule.Coeff n`.
-/

@[expose] public section

namespace ResidualNormalizedRootsTrace

/-- Place an actual nonnegative injective resolution in degrees 2,3,... . -/
def positiveTwo : (ComplexShape.up ℕ).Embedding (ComplexShape.up ℕ) :=
  ComplexShape.Embedding.mk' _ _ (fun i : ℕ ↦ i + 2) (by intro i j hij; dsimp at hij; omega)
    (by intro i j; change i + 1 = j ↔ (i + 2) + 1 = j + 2; omega)

instance positiveTwo_relIff : positiveTwo.IsRelIff := by
  unfold positiveTwo
  infer_instance

end ResidualNormalizedRootsTrace
