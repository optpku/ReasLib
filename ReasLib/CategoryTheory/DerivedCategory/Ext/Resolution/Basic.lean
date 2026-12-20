/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Algebra.Homology.DerivedCategory.KInjective
public import Mathlib.Algebra.Homology.DerivedCategory.KProjective
public import Mathlib.Algebra.Homology.HomotopyCategory.ShiftSequence
public import ReasLib.Algebra.Homology.CochainComplex.BoundedBelowReplacement.Resolution.Variable.Map.Preadditive
public import ReasLib.Algebra.Homology.CochainComplex.InjectiveResolution.Comparison.Preadditive
public import ReasLib.Algebra.Homology.CochainComplex.InjectiveResolution.FixedBound
public import ReasLib.Algebra.Homology.CochainComplex.InjectiveResolution.Horseshoe
public import ReasLib.Algebra.Homology.CochainComplex.ProjectiveResolution.Comparison.Preadditive
public import ReasLib.Algebra.Homology.CochainComplex.ProjectiveResolution.FixedBound
public import ReasLib.Algebra.Homology.CochainComplex.ProjectiveResolution.Horseshoe
public import ReasLib.CategoryTheory.DerivedCategory.Ext

@[expose] public section

/-!
# Basic Ext computations from cochain-complex resolutions

This leaf owns the two model-independent additive equivalences used to compute derived extension
groups from a chosen cochain-complex injective or projective resolution.  The comparison is
factored into named computation maps in `Resolution.Computation`; this file only keeps the
canonical bundled equivalences for compatibility with existing callers.
-/

open CategoryTheory ComplexShape DerivedCategory HomotopyCategory
open scoped DerivedExt

noncomputable section

universe w v u

namespace CochainComplex

section

variable {𝒜 : Type u} [Category.{v} 𝒜] [Abelian 𝒜] [HasDerivedCategory.{w} 𝒜]

local notation "KQ" => HomotopyCategory.quotient 𝒜 (up ℤ)

namespace InjectiveResolution

variable {Y : CochainComplex 𝒜 ℤ}

end InjectiveResolution

namespace ProjectiveResolution

variable {X : CochainComplex 𝒜 ℤ}

/-- The localization isomorphism induced by the comparison map of a projective resolution. -/
@[stacks 06XR]
noncomputable def comparisonIso (P : ProjectiveResolution X) :
    Q.obj P.complex ≅ Q.obj X :=
  asIso (Q.map P.π)

end ProjectiveResolution

end

end CochainComplex
