/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Compactification.FixedInterior
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FiniteType
public import ReasLib.AlgebraicGeometry.Scheme.FiniteTypeSeparatedOver
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.Pullback
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.CohomologyIn
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Complex.Perfect
public import ReasLib.CategoryTheory.Pretriangulated.CompactObject.Generation
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.HigherDirectImage
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.QuasiCompact
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.QuasiSeparated
public import ReasLib.AlgebraicGeometry.Scheme.HigherDirectImage.TopDegreeBaseChange
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Cohomology
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Sections
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FiberDimension
public import ReasLib.CategoryTheory.Abelian.Functor.CohomologicalDimension
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Bounded.RightDerived.Canonical
public import ReasLib.CategoryTheory.Triangulated.TStructure.Functor.Amplitude
public import ReasLib.CategoryTheory.Pretriangulated.HomotopyLimit.Definition
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Cohomology.Presheaf
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Limit.StageComparison
public import ReasLib.CategoryTheory.DerivedCategory.Truncation.Lower.Tower.Cone
public import ReasLib.CategoryTheory.Pretriangulated.HomotopyLimit.RepresentedHom
public import ReasLib.CategoryTheory.Pretriangulated.HomotopyLimit.Shift
public import Mathlib.Order.WithBotTop
public import ReasLib.CategoryTheory.Pretriangulated.BrownRepresentability
public import ReasLib.CategoryTheory.DerivedCategory.CohomologyIn.ToUnbounded
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Coherent
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.FiniteLocallyFree.Rank
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.TensorUnit
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.FiniteFreeRetract
public import ReasLib.CategoryTheory.Monoidal.Invertible.Closed
import ReasLib.AlgebraicGeometry.Scheme.Module.FiniteLocallyFree.Affine
import ReasLib.AlgebraicGeometry.Scheme.Module.FiniteLocallyFree.Rank
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.DeligneSystem.ExtensionByZero
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.Pushforward.RightAdjoint.PlusModel
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Pushforward
public import ReasLib.CategoryTheory.Pro.Presentation
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure

/-!
# Pro-objects and the compact-support Hom bifunctor

A sequential inverse system can be mapped termwise along a functor and then
viewed as a pro-object via `mapSequentialPro`. For finite-type separated
schemes over a Noetherian base, `compactSupportHom` takes the Hom from the
compact-support pushforward of a bounded coherent complex to a bounded-below
coherent complex embedded in the pro-category. This is the Hom bifunctor used
to formulate the compact-support adjunction.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory Opposite Limits
open AlgebraicGeometry.Scheme
open AlgebraicGeometry.Scheme.ModuleDerived
open AlgebraicGeometry.Scheme.Modules
open Scheme.Compactification.Of
open DerivedCategory
open DerivedCategory.Bounded.CohomologyIn
open DerivedCategory.Plus
open DerivedCategory.Plus.CohomologyIn
open RingedSpace
open scoped DerivedCategory.CohomologyIn

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.ModuleDerived.CompactSupport

/-- Module sheaves on a scheme carry the standard derived category. -/
noncomputable instance hasDerivedCategory_schemeModules (X : Scheme.{u}) :
    HasDerivedCategory (Mod(X.ringCatSheaf)) :=
  schemeModulesHasDerivedCategory X

variable {C : Type*} [Category.{u + 1} C] {D : Type*} [Category.{u + 1} D]

/-- Sequential mapping of inverse systems indexed by `OrderDual ℕ+` along a functor,
obtained by whiskering and then forming the associated pro-object. -/
noncomputable def mapSequentialPro (F : C ⥤ D) :
    ((OrderDual ℕ+) ⥤ C) ⥤ Pro D :=
  (Functor.whiskeringRight (OrderDual ℕ+) C D).obj F ⋙
    @Pro.lim D _ (OrderDual ℕ+) _ _ _ _

/-- The Hom bifunctor represented by a compact-support pushforward valued in the
pro-category of coherent bounded-below derived objects. -/
noncomputable def compactSupportHom
    {S : Scheme.{u}} [IsNoetherian S]
    {X Y : Scheme.FiniteTypeSeparatedOver S}
    (Rf : Dᵇ[SheafOfModules.isCoherent (Over.left X.obj).ringCatSheaf] ⥤
      Pro D⁺[SheafOfModules.isCoherent (Over.left Y.obj).ringCatSheaf]) :
    (Dᵇ[SheafOfModules.isCoherent (Over.left X.obj).ringCatSheaf])ᵒᵖ ×
        D⁺[SheafOfModules.isCoherent (Over.left Y.obj).ringCatSheaf] ⥤ Type (u + 1) :=
  (Rf.op.prod
      (Pro.yoneda : D⁺[SheafOfModules.isCoherent (Over.left Y.obj).ringCatSheaf] ⥤
        Pro D⁺[SheafOfModules.isCoherent (Over.left Y.obj).ringCatSheaf])) ⋙
    Functor.hom (Pro D⁺[SheafOfModules.isCoherent (Over.left Y.obj).ringCatSheaf])

end AlgebraicGeometry.Scheme.ModuleDerived.CompactSupport
