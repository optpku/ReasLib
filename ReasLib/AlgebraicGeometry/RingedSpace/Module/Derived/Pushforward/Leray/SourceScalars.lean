/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.SpectralSequence.Grothendieck.Map
public import ReasLib.CategoryTheory.DisplayedCategory.Total.Transport
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Bounded.RightDerived.Canonical
public import Mathlib.Algebra.Homology.DerivedCategory.DerivabilityStructureInjectives
public import ReasLib.Algebra.Homology.SpectralSequence.Grothendieck.Degeneration
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Basic
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Bounded.Acyclic.Characterization
public import Mathlib.CategoryTheory.Sites.GlobalSections
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Stalk
public import ReasLib.Algebra.Homology.DerivedCategory.AddCommGrpCat
public import ReasLib.CategoryTheory.Sites.AbelianSheaf.Derived
public import ReasLib.CategoryTheory.Sites.Cohomology.Ext
public import ReasLib.CategoryTheory.Sites.Cohomology.Presheaf
public import ReasLib.AlgebraicGeometry.RingedSite.Module.GlobalSections.Derived
public import ReasLib.CategoryTheory.Sites.GlobalSections.Terminal
public import ReasLib.CategoryTheory.Limits.ChangeOfIndex
public import ReasLib.Algebra.Category.ModuleCat.ChangeOfRings.Exact
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Basic
public import ReasLib.Algebra.Homology.CochainComplex.InjectiveResolution.Comparison.Preadditive
public import ReasLib.Algebra.Homology.CochainComplex.InjectiveResolution.FixedBound
public import ReasLib.Algebra.Homology.CochainComplex.InjectiveResolution.Horseshoe
public import ReasLib.CategoryTheory.Functor.FullyFaithful.Target
public import ReasLib.CategoryTheory.Functor.Derived.ComputesAt.FullyFaithful
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Bounded.RightDerived.Cochain
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Sections
public import ReasLib.AlgebraicGeometry.RingedSite.Module.ChangeOfRings
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.OpensRingedSite.Basic
public import ReasLib.AlgebraicGeometry.RingedSpace.PushforwardStructure
public import ReasLib.CategoryTheory.Homology.SpectralSequence.ChangeOfCategory
public import ReasLib.CategoryTheory.Homology.SpectralSequence.Comparison
import Mathlib.Tactic.CrossRefAttribute

/-!
# Source-scalar structure on the Leray spectral sequence

Replacing `f : X ⟶ Y` by `X ⟶ (Y, f_* 𝒪_X)` produces a Leray spectral sequence valued in
modules over the global section ring of the pushed-forward structure sheaf.  This ring is
canonically isomorphic to `Γ(X, 𝒪_X)`.  A comparison package records that forgetting this module
structure recovers the ordinary additive Leray sequence from the second page onward.
-/

@[expose] public section

open CategoryTheory
open AlgebraicGeometry
open scoped RingedSpace.Hom

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.ModuleLeray.SourceScalars

variable {X Y : RingedSpace.{u}}

/-- The global section ring of the pushed-forward structure sheaf. -/
@[stacks 01F3 "source scalar ring for Leray"]
abbrev ring (f : X ⟶ Y) : CommRingCat.{u} :=
  RingedSpace.globalSectionsRing (RingedSpace.Hom.PushforwardStructure.target f)

/-- The forgetful functor from modules over the source scalar ring to additive groups. -/
@[stacks 01F3 "forgetting source scalars"]
abbrev forget (f : X ⟶ Y) : ModuleCat (ring f) ⥤ AddCommGrpCat.{u} :=
  forget₂ (ModuleCat (ring f)) AddCommGrpCat.{u}

end AlgebraicGeometry.RingedSpace.ModuleLeray.SourceScalars
