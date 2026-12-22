/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Module.GlobalSections.Derived
public import ReasLib.CategoryTheory.Sites.GlobalSections.Terminal
public import ReasLib.CategoryTheory.Limits.ChangeOfIndex
public import ReasLib.Algebra.Category.ModuleCat.ChangeOfRings.Exact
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
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Composition.BoundedBelow.Square
public import ReasLib.CategoryTheory.Functor.Derived.Exact
public import ReasLib.CategoryTheory.ObjectProperty.FullSubcategory.Restriction.Adjunction
public import ReasLib.CategoryTheory.Functor.Derived.Adjunction.Restriction
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Pullback
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Exact.Homology
import Mathlib.Tactic.CrossRefAttribute

/-!
# Cohomology maps induced by an f-map

Applying homology to the bounded change-of-space map produces a morphism of
`Γ(Y, 𝒪_Y)`-modules.  The restriction of scalars in the target is retained, so this owner is
strictly stronger than the underlying additive-group map.
-/

@[expose] public section

open CategoryTheory TopologicalSpace

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.Module.Derived.GlobalSections.Bounded

variable {X Y : RingedSpace.{u}}

end AlgebraicGeometry.RingedSpace.Module.Derived.GlobalSections.Bounded

namespace AlgebraicGeometry.RingedSpace.Module.Derived.GlobalSections

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

variable {T' T : RingedSpace.{u}}

/-- Restriction of scalars commutes canonically with homology of derived modules. -/
noncomputable abbrev restrictionHomologyIso (a : T' ⟶ T)
    (K : DerivedCategory (ModuleCat
      (RingedSpace.sectionsRingOnOpen T' (RingedSpace.preimageOpen a ⊤)))) (n : ℤ) :
    (RingedSpace.moduleSectionsRestrictionFunctor a ⊤).obj
        ((DerivedCategory.homologyFunctor
          (ModuleCat (RingedSpace.sectionsRingOnOpen T'
            (RingedSpace.preimageOpen a ⊤))) n).obj K) ≅
      (DerivedCategory.homologyFunctor
        (ModuleCat (RingedSpace.globalSectionsRing T)) n).obj
          ((RingedSpace.moduleSectionsRestrictionDerived a ⊤).obj K) :=
  exactFunctor_homology_iso_mapDerivedCategory
    (RingedSpace.moduleSectionsRestrictionFunctor a ⊤) K n

end AlgebraicGeometry.RingedSpace.Module.Derived.GlobalSections
