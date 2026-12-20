/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

/-
Adapted from AxiomMath/Stacks, revision c496df0d9beea9deaeabcea8492605f9a0a2313b.
Source: https://github.com/AxiomMath/Stacks
Released under Apache 2.0 license as described in LICENSES/Stacks.LICENSE.
-/

module
public import ReasLib.RingTheory.Kaehler.DeRham.DividedPowers.SquareZero
public import ReasLib.AlgebraicGeometry.Crystalline.Completed.Geometry
public import ReasLib.AlgebraicGeometry.Crystalline.Module.Sections
public import ReasLib.AlgebraicGeometry.Crystalline.Sheaf
public import ReasLib.AlgebraicGeometry.Scheme.Sites.AssociatedModule.StandardSmall
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Monoidal.Ringed
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.SheafificationAdjunction
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.TensorUnit
public import ReasLib.CategoryTheory.Monoidal.Flat
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.ChangeOfRings
public import ReasLib.Algebra.Category.CommRingCat.Colimits
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Module.PullbackSections
public import ReasLib.Algebra.Category.CommRingCat.ULift

/-!
# Square-zero geometry for affine crystalline connections

For an affine thickening with divided powers, the module describes the base and
closed-fibre maps of the square-zero extension by relative divided-power
differentials. The base map comes from the inclusion of the original ring into
the extension, and the closed-fibre map uses the identification of the extended
quotient with the original quotient.
-/

@[expose] public section
open KaehlerDifferential.DeRham
open AlgebraicGeometry CategoryTheory
open scoped TensorProduct
universe u
namespace CrystallinePDSquareZeroGeometry

variable (A B : Type u) [CommRing A] [CommRing B] [Algebra A B]
variable {J : Ideal B} (δ : DividedPowers J)
variable [Module Bᵐᵒᵖ (ambientDividedPowerDifferential (A := A) (B := B) δ)]
variable [IsCentralScalar B (ambientDividedPowerDifferential (A := A) (B := B) δ)]

variable {S X : Scheme.{u}} (I : S.IdealSheafData)
variable (γ : ∀ V : S.affineOpens, DividedPowers (I.ideal V))
variable (hc : ∀ (V : S.affineOpens) (a : Γ(S, V)),
  (γ V).IsDPMorphism (γ (S.affineBasicOpen a))
    (S.presheaf.map (homOfLE (S.basicOpen_le a)).op).hom)
variable (x₀ : X ⟶ I.subscheme)
variable (base : Spec (.of B) ⟶ S) (fibre : Spec (.of (B ⧸ J)) ⟶ X)
variable (comm : Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J)) ≫ base =
  fibre ≫ x₀ ≫ I.subschemeι)

/-- The extended closed-fibre map uses the genuine quotient equivalence. -/
noncomputable def extendedFibre :=
  Spec.map (CommRingCat.ofHom (CrystallinePDDeRham.closedFibreEquiv A B δ).symm.toRingHom) ≫ fibre

/-- The extended base map uses the first-coordinate ring inclusion. -/
noncomputable def extendedBase :=
  Spec.map (CommRingCat.ofHom (TrivSqZeroExt.inlHom B (ambientDividedPowerDifferential (A := A) (B := B) δ))) ≫ base

variable (hJ : ∀ x ∈ J, IsNilpotent x)

variable (hopen : IsOpenImmersion fibre)

end CrystallinePDSquareZeroGeometry
