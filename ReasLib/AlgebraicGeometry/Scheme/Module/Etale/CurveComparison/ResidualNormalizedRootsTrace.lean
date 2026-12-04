/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module
public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.ResidualGeometricSiteComparison
public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.CentralRootsPullback
public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.SourceEndpointAssembly
public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.EquivariantTopTrace
public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.NoncommCompletedCochainTransport
public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.NoncommCompactificationTransport
public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.FieldExactTransport
public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.FieldGeometricAdjunction
public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.SpecifiedDerivedRepresentative

/-!
# Cohomological placement for the normalized roots trace

`ResidualNormalizedRootsTrace.positiveTwo` embeds the nonnegative cochain
shape into itself by sending degree `i` to `i + 2`. The embedding preserves
and reflects the successor relation, so extension along it places an
injective resolution in degrees two and above. The coefficient abbreviation
`ResidualNormalizedRootsTrace.A` selects the coefficient ring for the sheaf
of `n`th roots of unity.
-/

@[expose] public section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Action.ModuleCat
open AlgebraicGeometry AlgebraicGeometry.Scheme AlgebraicGeometry.SchemeOverField
noncomputable section
universe u

namespace ResidualNormalizedRootsTrace
variable {k : Type u} [Field k]
variable (n : ℕ) [NeZero n]
abbrev A := ActualRootsModule.Coeff.{u} n
variable (X : SchemeOverField k) [hcurve : Curve X] [hsmooth : Smooth X.hom]
variable [hconnected : GeometricallyConnected X.hom]
variable (P : Compactification.Of (Spec (CommRingCat.of k)) X)
variable [∀ Y : Scheme.{u}, HasWeakSheafify Y.smallEtaleTopology (ModuleCat.{u + 1} (A.{u} n))]
variable [∀ Y : Scheme.{u}, HasSheafify Y.smallEtaleTopology AddCommGrpCat.{u + 1}]
variable [∀ Y : Scheme.{u}, HasExt.{u + 1} (Sheaf Y.smallEtaleTopology AddCommGrpCat.{u + 1})]
variable [∀ Y : Scheme.{u}, EnoughInjectives (Sheaf Y.smallEtaleTopology AddCommGrpCat.{u + 1})]
variable [∀ Y : Scheme.{u}, EnoughInjectives (Sheaf Y.smallEtaleTopology (ModuleCat.{u + 1} (A.{u} n)))]
variable [∀ Y : Scheme.{u}, Y.smallEtaleTopology.HasSheafCompose
  (forget₂ (ModuleCat.{u + 1} (A.{u} n)) AddCommGrpCat.{u + 1})]
variable [∀ {Y Z : Scheme.{u}} (f : Y ⟶ Z) (F : Z.Etaleᵒᵖ ⥤ ModuleCat.{u + 1} (A.{u} n)),
  (smallEtalePullback f).op.HasLeftKanExtension F]
variable [∀ {Y Z : Scheme.{u}} (f : Y ⟶ Z) (F : Z.Etaleᵒᵖ ⥤ AddCommGrpCat.{u + 1}),
  (smallEtalePullback f).op.HasLeftKanExtension F]
variable [∀ {Y Z : Scheme.{u}} (j : Y ⟶ Z) [IsOpenImmersion j] (F : Y.Etaleᵒᵖ ⥤ ModuleCat.{u + 1} (A.{u} n)),
  (etaleRestriction j).op.HasLeftKanExtension F]
variable [∀ {Y Z : Scheme.{u}} (j : Y ⟶ Z) [IsOpenImmersion j] (F : Y.Etaleᵒᵖ ⥤ AddCommGrpCat.{u + 1}),
  (etaleRestriction j).op.HasLeftKanExtension F]

variable (hn : IsUnit (n : k))

variable [HasDerivedCategory (ModuleCat.{u + 1}
  (completedGroupRing (A.{u} n) Gal(AlgebraicClosure k/k)))]

variable (Q : Compactification.Of (Spec (CommRingCat.of k)) X)
variable (f : Q.obj.right ⟶ P.obj.right)
variable (hcart : IsPullback (𝟙 X.left) (Compactification.Of.ι Q) (Compactification.Of.ι P) f.left)
variable [hproper : IsProper f.left]

variable [HasDerivedCategory (Sheaf (Spec (CommRingCat.of k)).smallEtaleTopology
  (ModuleCat.{u + 1} (A.{u} n)))]

/-- Place an actual nonnegative injective resolution in degrees 2,3,... . -/
def positiveTwo : (ComplexShape.up ℕ).Embedding (ComplexShape.up ℕ) :=
  ComplexShape.Embedding.mk' _ _ (fun i : ℕ ↦ i + 2) (by intro i j hij; dsimp at hij; omega)
    (by intro i j; change i + 1 = j ↔ (i + 2) + 1 = j + 2; omega)

instance positiveTwo_relIff : positiveTwo.IsRelIff := by
  unfold positiveTwo
  infer_instance

end ResidualNormalizedRootsTrace
