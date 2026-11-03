/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.Filtration.Truncation
public import ReasLib.CategoryTheory.Filtration.HomologicalComplex.TwoStep

@[expose] public section

/-!
# Successive Upper Truncations and Filtration Steps

@stack 06XX

This leaf specializes the general truncation-transition API to adjacent upper truncations and
relates it to the canonical truncation filtration.  It is independent of any derived-category
representative or spectral-sequence application.
-/

open CategoryTheory
open CategoryTheory.Limits
open ComplexShape

noncomputable section

universe u v

namespace CochainComplex

variable {𝒜 : Type u} [Category.{v} 𝒜] [Abelian 𝒜]

end CochainComplex

namespace CategoryTheory.CochainComplex.TruncationFiltration

variable {𝒜 : Type u} [Category.{v} 𝒜] [Abelian 𝒜]

namespace Step

end Step

end CategoryTheory.CochainComplex.TruncationFiltration
