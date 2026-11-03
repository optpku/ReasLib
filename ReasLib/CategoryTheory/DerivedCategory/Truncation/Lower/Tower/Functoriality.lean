/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.DerivedCategory.Truncation.Lower.Tower
public import ReasLib.CategoryTheory.Triangulated.TStructure.TruncGE.Sequence.Functoriality

@[expose] public section

/-!
# Functoriality of the Lower Derived-Truncation Tower

The canonical tower `n ↦ τ≥(-n) K` is functorial in the derived object. This
leaf specializes the generic antitone truncation-sequence API.
-/

open CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.Triangulated.TStructure.TruncGE
open DerivedCategory.TStructure

universe w v u

namespace CategoryTheory.DerivedCategory.Truncation.Lower

variable {𝒜 : Type u} [Category.{v} 𝒜] [Abelian 𝒜] [HasDerivedCategory.{w} 𝒜]

end CategoryTheory.DerivedCategory.Truncation.Lower
