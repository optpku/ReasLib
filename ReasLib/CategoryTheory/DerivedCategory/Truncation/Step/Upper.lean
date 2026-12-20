/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.CategoryTheory.DerivedCategory.Concentrated.Basic
public import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLTGE
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Upper Successive-Truncation Steps

This module exposes the degree-`n` specialization of Mathlib's functorial
triangle `t.triangleLTLTGELT n (n + 1)`.  Its third term is compared with the
underlying object of the canonical bundled truncation piece; the homology
information remains in `DerivedCategory.Truncation.Piece`.

The object and morphism computations of the triangle are inherited directly
from the `@[simps]` API of `t.triangleLTLTGELT`, so no parallel projection API
is introduced here.
-/

open CategoryTheory
open CategoryTheory.Pretriangulated
open DerivedCategory.TStructure

universe w v u

noncomputable section

namespace CategoryTheory.DerivedCategory.TruncLE.Step

variable (𝒜 : Type u) [Category.{v} 𝒜] [Abelian 𝒜] [HasDerivedCategory.{w} 𝒜]

/-- The functorial upper successive-truncation triangle in degree `n`, with
terms `τ<n`, `τ<n+1`, and the upper-first degree-`n` piece. -/
@[stacks 08J5]
noncomputable abbrev triangle (n : ℤ) :
    DerivedCategory 𝒜 ⥤ Triangle (DerivedCategory 𝒜) :=
  t.triangleLTLTGELT n (n + 1) (le_add_of_nonneg_right zero_le_one)

end CategoryTheory.DerivedCategory.TruncLE.Step

end
