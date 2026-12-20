/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Algebra.Homology.DerivedCategory.Basic
public import ReasLib.Algebra.Homology.CochainComplex.Filtration.Truncation
public import ReasLib.CategoryTheory.Filtration.HomologicalComplex.TwoStep

@[expose] public section

/-!
# Truncation filtrations of derived-category representatives

@stack 015X

This leaf packages the canonical truncation filtration on the selected cochain-complex
representative of an object of a derived category. It is independent of a particular abelian
category, boundedness convention, or spectral-sequence application.
-/

open CategoryTheory

noncomputable section

universe w v u

namespace CategoryTheory.DerivedCategory

variable {𝒜 : Type u} [Category.{v} 𝒜] [Abelian 𝒜] [HasDerivedCategory.{w} 𝒜]

/-- The canonical truncation filtration on the chosen cochain-complex representative of a
derived-category object. -/
@[stacks 015X "derived representative truncation filtration"]
abbrev truncationFilteredPreimage (K : DerivedCategory 𝒜) : FilteredComplex 𝒜 :=
  (DerivedCategory.Q.objPreimage K).truncationFiltration

namespace TruncationFilteredPreimage

end TruncationFilteredPreimage

end CategoryTheory.DerivedCategory
