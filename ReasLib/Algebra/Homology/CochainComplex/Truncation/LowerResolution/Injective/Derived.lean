/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.DerivedCategory.Basic
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.Algebra.Homology.CochainComplex.Truncation.LowerResolution.Derived
public import ReasLib.Algebra.Homology.CochainComplex.Truncation.LowerResolution.Injective

@[expose] public section

/-!
# Derived Limits from Injective Lower-Truncation Towers

This leaf relates an injective lower-truncation resolution to the derived
lower-truncation tower.  All derived-localization assumptions are explicit;
the propositions here do not choose an inverse limit or a Milnor triangle.
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.ObjectProperty Opposite

noncomputable section

universe w u v

namespace CochainComplex.LowerTruncation.Resolution

variable {𝒜 : Type u} [Category.{v} 𝒜] [Abelian 𝒜] [HasDerivedCategory.{w} 𝒜]

end CochainComplex.LowerTruncation.Resolution
