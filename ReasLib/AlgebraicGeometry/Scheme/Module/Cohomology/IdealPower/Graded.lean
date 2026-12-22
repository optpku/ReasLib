/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Graded.Module
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Ideal
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Monoidal.Ringed
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.SheafificationAdjunction
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.TensorUnit
public import ReasLib.CategoryTheory.Monoidal.Invertible
public import ReasLib.CategoryTheory.MonoidalCategory.TensorPower
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Tensor.Bilinear
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.HigherDirectImage
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
public import ReasLib.Algebra.Category.Grp.Presheaf.Derived
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Basic
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Pushforward
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Sections
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Bounded.Acyclic.Basic
public import ReasLib.Algebra.Homology.HomotopyCategory.QuasiIso.Bounded.Refinement
public import ReasLib.CategoryTheory.Filtered.EssentiallyConstant.FullSubcategory.Comparison
public import ReasLib.CategoryTheory.Functor.Derived.ComputesAt.Value
public import ReasLib.Algebra.Homology.CochainComplex.InjectiveResolution.Comparison.Preadditive
public import ReasLib.Algebra.Homology.CochainComplex.InjectiveResolution.FixedBound
public import ReasLib.Algebra.Homology.CochainComplex.InjectiveResolution.Horseshoe
public import ReasLib.CategoryTheory.Functor.FullyFaithful.Target
public import ReasLib.CategoryTheory.Functor.Derived.ComputesAt.FullyFaithful
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Bounded.RightDerived.Cochain
public import ReasLib.CategoryTheory.DerivedCategory.Functor.TotalRightDerived.Homotopy.BoundedBelow
public import
  ReasLib.CategoryTheory.DerivedCategory.Functor.Bounded.RightDerived.Degree.InjectiveResolution
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Pullback
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Cohomology.Basic
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.KFlatResolution
public import ReasLib.Algebra.Homology.DerivedCategory.Monoidal.KFlat
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
public import ReasLib.CategoryTheory.DerivedCategory.Monoidal.Tensor
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Graded.IntMonoidal
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.InternalHom
public import ReasLib.Algebra.Homology.CochainComplex.Monoidal.Closed
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Site
public import ReasLib.Algebra.Homology.CochainComplex.Nat.Derived
public import ReasLib.Algebra.Homology.Embedding.Functor
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Exact
public import ReasLib.CategoryTheory.DerivedCategory.Ext.TStructure
public import ReasLib.CategoryTheory.ObjectProperty.FullSubcategory.Restriction.Adjunction
public import ReasLib.CategoryTheory.Functor.Derived.Adjunction.Restriction
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Pullback.Composition
public import ReasLib.CategoryTheory.Adjunction.BaseChange
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.BaseChange
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.TopSections
public import ReasLib.AlgebraicGeometry.Scheme.Module.Pullback.Monoidal
public import ReasLib.AlgebraicGeometry.Scheme.Module.Pullback.Restriction
public import ReasLib.AlgebraicGeometry.Scheme.Module.Quasicoherent.Pullback
public import ReasLib.AlgebraicGeometry.Scheme.Module.Quasicoherent.Pushforward
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.QuasiCompact
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.QuasiSeparated
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Projective.Basic
public import Mathlib.AlgebraicGeometry.Noetherian
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Coherent
public import ReasLib.CategoryTheory.ObjectProperty.Representatives
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.FiniteLocallyFree.Rank
import ReasLib.AlgebraicGeometry.Scheme.Module.FiniteLocallyFree.Affine
import ReasLib.AlgebraicGeometry.Scheme.Module.FiniteLocallyFree.Rank
public import ReasLib.AlgebraicGeometry.Scheme.Module.Support.Proper
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.GlobalSections.Linear
public import ReasLib.AlgebraicGeometry.Scheme.IdealSheafData.Spec
public import ReasLib.AlgebraicGeometry.Scheme.Module.Quasicoherent
public import ReasLib.AlgebraicGeometry.Scheme.Module.RingedSpace
public import ReasLib.AlgebraicGeometry.Scheme.IdealSheafData.Rees
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Graded.Module.LocalFiniteType
public import Mathlib.CategoryTheory.Subobject.Lattice
public import Mathlib.CategoryTheory.Subobject.Limits

/-!
# Graded higher direct images of ideal-power products

The graded `𝒪_Y`-module sheaf
`M = ⨁_{n ≥ 0} R^p f_*(I^n F)` over the Rees algebra `A = ⨁_{n ≥ 0} I^n`,
together with the homogeneous action maps
`I^n ⊗ R^p f_*(I^m F) ⟶ R^p f_*(I^{n+m} F)`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open AlgebraicGeometry.RingedSpace.Hom
open SheafOfModules.RingedSite

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Hom
namespace IdealPowerCohomology

variable {Y : Scheme.{u}}

/-- The zero module sheaf on `Y`, used for negative graded pieces. -/
noncomputable abbrev zeroModule : Y.Modules :=
  Scheme.Modules.fromRingedSpaceObj Y (⊥ : Y.IdealSheafData).toModule

/-- The inclusion of `(I.comap f)^n` into the structure module on `X`. -/
noncomputable def comapPowerArrow (I : Y.IdealSheafData) {X : Scheme.{u}}
    (f : X ⟶ Y) (n : ℕ) :
    Scheme.Modules.fromRingedSpaceObj X ((I.comap f) ^ n).toModule ⟶
      (SheafOfModules.unit X.ringCatSheaf : X.Modules) :=
  Scheme.Modules.fromRingedSpaceMap X ((I.comap f) ^ n).toSubobject.arrow

/-- Restriction square of `f` along an open of `Y`. -/
theorem restriction_commSq {X : Scheme.{u}} (f : X ⟶ Y) (U : Y.Opens) :
    CommSq (f ⁻¹ᵁ U).ι.toShHom (f ∣_ U).toShHom f.toShHom U.ι.toShHom :=
  ⟨((rfl :
        ((f ⁻¹ᵁ U).ι ≫ f).toShHom = (f ⁻¹ᵁ U).ι.toShHom ≫ f.toShHom).symm.trans
      ((congrArg (fun φ : (f ⁻¹ᵁ U).toScheme ⟶ Y ↦ φ.toShHom)
          (morphismRestrict_ι f U).symm).trans
        (rfl : ((f ∣_ U) ≫ U.ι).toShHom = (f ∣_ U).toShHom ≫ U.ι.toShHom)))⟩

/-- A local section of `I^n` on `U`, as a global section of the restriction to `U`. -/
noncomputable def restrictReesSection (I : Y.IdealSheafData) (n : ℕ) (U : Y.Opens)
    (a : (IdealSheafData.reesAlgebraObj I n).val.obj (Opposite.op U)) :
    ((IdealSheafData.reesAlgebraObj I n).restrict U.ι).val.obj
      (Opposite.op (⊤ : Opens U.toScheme)) :=
  ((IdealSheafData.reesAlgebraObj I n).val.map
      (eqToHom (congrArg Opposite.op (Scheme.Opens.ι_image_top U).symm))).hom a

/-- Identify a section of a module sheaf on `U` with a global section of its restriction. -/
noncomputable def restrictOpenSection {Y : Scheme.{u}} (M : Y.Modules) (U : Y.Opens)
    (x : M.val.obj (Opposite.op U)) :
    (M.restrict U.ι).val.obj (Opposite.op (⊤ : Opens U.toScheme)) :=
  (M.val.map
      (eqToHom (congrArg Opposite.op (Scheme.Opens.ι_image_top U).symm))).hom x

/-- Recover a section of a module sheaf on `U` from a global section of its restriction. -/
noncomputable def unrestrictOpenSection {Y : Scheme.{u}} (M : Y.Modules) (U : Y.Opens)
    (x : (M.restrict U.ι).val.obj (Opposite.op (⊤ : Opens U.toScheme))) :
    M.val.obj (Opposite.op U) :=
  (M.val.map
      (eqToHom (congrArg Opposite.op (Scheme.Opens.ι_image_top U)))).hom x

variable {Y : Scheme.{u}} (I : Y.IdealSheafData) [I.toModule.IsQuasicoherent]
variable {X : Scheme.{u}} (f : X ⟶ Y) (F : X.Modules) (p : ℕ)

end IdealPowerCohomology
end AlgebraicGeometry.Scheme.Hom
