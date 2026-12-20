/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Algebra.Homology.HomotopyCategory.Termwise.BoundedAbove
public import ReasLib.CategoryTheory.DerivedCategory.BoundedLocalization
public import ReasLib.Algebra.Homology.CochainComplex.ProjectiveResolution.Comparison.Preadditive
public import ReasLib.Algebra.Homology.CochainComplex.ProjectiveResolution.FixedBound
public import ReasLib.Algebra.Homology.CochainComplex.ProjectiveResolution.Horseshoe
public import Mathlib.Algebra.Homology.DerivedCategory.KProjective

/-!
# Bounded-above complexes of projectives in the derived category

For an abelian category with a derived category,
`CategoryTheory.HomotopyCategory.Minus.Projective.toDerived` sends a bounded-above complex
of projective objects to its image in the bounded-above derived category. It is the
composite of the inclusion of the full subcategory of termwise projective complexes
in the bounded-above homotopy category and localization at quasi-isomorphisms.
-/

@[expose] public section

open CategoryTheory

universe w v u

namespace CategoryTheory.HomotopyCategory.Minus.Projective

variable (𝒜 : Type u) [Category.{v} 𝒜] [Abelian 𝒜] [HasDerivedCategory.{w} 𝒜]

/-- The canonical comparison functor from the bounded-above homotopy category of
termwise-projective complexes to the bounded-above derived category. -/
noncomputable abbrev toDerived :
    HomotopyCategory.Minus.TermsIn 𝒜 (isProjective 𝒜) ⥤ DerivedCategory.Minus 𝒜 :=
  ObjectProperty.ι (HomotopyCategory.Minus.termsIn 𝒜 (isProjective 𝒜)) ⋙
    DerivedCategory.Minus.Qh 𝒜

namespace toDerived

variable {𝒜}

end toDerived

end CategoryTheory.HomotopyCategory.Minus.Projective
