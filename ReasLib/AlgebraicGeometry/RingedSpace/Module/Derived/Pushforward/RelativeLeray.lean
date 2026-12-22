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
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Basic
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Bounded.Acyclic.Characterization
public import ReasLib.Algebra.Homology.DerivedCategory.AddCommGrpCat
public import ReasLib.CategoryTheory.Sites.AbelianSheaf.Derived
public import ReasLib.CategoryTheory.Sites.Cohomology.Ext
public import ReasLib.CategoryTheory.Sites.Cohomology.Presheaf
public import Mathlib.CategoryTheory.Sites.GlobalSections
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Basic
public import ReasLib.Algebra.Homology.CochainComplex.InjectiveResolution.Comparison.Preadditive
public import ReasLib.Algebra.Homology.CochainComplex.InjectiveResolution.FixedBound
public import ReasLib.Algebra.Homology.CochainComplex.InjectiveResolution.Horseshoe
public import ReasLib.CategoryTheory.Functor.FullyFaithful.Target
public import ReasLib.CategoryTheory.Functor.Derived.ComputesAt.FullyFaithful
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Bounded.RightDerived.Cochain
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.HigherDirectImage
public import ReasLib.AlgebraicGeometry.RingedSite.Module.ChangeOfRings
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.OpensRingedSite.Basic
import Mathlib.Tactic.CrossRefAttribute

/-!
# Relative Leray spectral sequences on ringed spaces

The data owners in this leaf are definitional specializations of
`RingedSite.Hom.RelativeLeray` to opens ringed sites.  The companion propositions compare their
generic targets with the ordinary ringed-space higher-direct-image notation; no second realization
or map structure is introduced.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry RingedSpace.Hom

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.ModuleRelativeLeray

variable {X Y Z : RingedSpace.{u}}

/-- The textbook ordinary page-two target `R^p g_* (R^q f_* F)`. -/
@[stacks 01F6 "higher-direct-image relative Leray page two"]
abbrev higherDirectImagePageTwo (f : X ⟶ Y) (g : Y ⟶ Z) (F : X.Modules)
    (p q : ℕ) : Z.Modules :=
  higherDirectImageModule g (higherDirectImageModule f F q) p

/-- The textbook ordinary abutment `R^n (g ∘ f)_* F`. -/
@[stacks 01F6 "higher-direct-image relative Leray abutment"]
abbrev higherDirectImageAbutment (f : X ⟶ Y) (g : Y ⟶ Z) (F : X.Modules)
    (n : ℕ) : Z.Modules :=
  higherDirectImageModule (f ≫ g) F n

namespace BoundedBelow

end BoundedBelow

end AlgebraicGeometry.RingedSpace.ModuleRelativeLeray
