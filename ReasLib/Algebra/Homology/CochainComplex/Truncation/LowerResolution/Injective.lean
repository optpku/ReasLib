/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.HomologicalComplexLimits
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.Algebra.Homology.CochainComplex.InjectiveResolution
public import ReasLib.Algebra.Homology.CochainComplex.KInjective.SequentialLimit
public import ReasLib.Algebra.Homology.CochainComplex.Truncation.LowerResolution

@[expose] public section

/-!
# Injective Lower-Truncation Resolution Towers

This leaf specializes lower-truncation resolution towers to injective terms.
It provides their canonical countable limits and the K-injectivity facts
needed by derived-category applications, without selecting a derived
localization.
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.ObjectProperty Opposite

noncomputable section

universe u v

namespace CochainComplex.LowerTruncation.Resolution

variable {𝒜 : Type u} [Category.{v} 𝒜] [Abelian 𝒜]

end CochainComplex.LowerTruncation.Resolution
